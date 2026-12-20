import Submission.TreeSurgery
import Submission.Distances

/-!
Memory layout (`GraphMem`), adjacency-list representation (`AdjListRep`),
and full Hollow Heap state invariant (`HeapInv`) connecting flat `Frontier.RAM`
arrays to a ghost forest `F : List HTree`.
-/

namespace HollowSSSP

open Frontier Frontier.RAM
open scoped ENNReal NNReal

/-- Outgoing edge list of vertex `u` in reverse edge-index order (as built by `stmtBuildAdj`). -/
def outEdges (G : Graph) (u : Fin G.n) : List (Fin G.m) :=
  (List.finRange G.m).reverse.filter (fun e => G.src e == u)

theorem mem_outEdges {G : Graph} {u : Fin G.n} {e : Fin G.m} :
    e ∈ outEdges G u ↔ G.src e = u := by
  simp [outEdges]

theorem nodup_outEdges (G : Graph) (u : Fin G.n) : (outEdges G u).Nodup :=
  (List.nodup_reverse.mpr (List.nodup_finRange G.m)).filter _

/-- Singly-linked adjacency list representation in `enext` terminated by `G.m`. -/
def AdjListRep (st : Memory) (G : Graph) : ℕ → List (Fin G.m) → Prop
  | ptr, [] => ptr = G.m
  | ptr, e :: rest => ptr = e.val ∧ AdjListRep st G (st.wa "enext" e.val) rest

/-- Static memory layout invariant holding throughout the entire Dijkstra main loop. -/
structure GraphMem (G : Graph) (st : Memory) : Prop where
  n_pos : 0 < G.n
  w_n : st.w "n" = G.n
  w_m : st.w "m" = G.m
  w_logNM : st.w "logNM" = Nat.log 2 (G.n + G.m + 1)
  w_maxRankCap : st.w "maxRankCap" = 2 * Nat.log 2 (G.n + G.m + 1) + 4
  w_nodeCap : st.w "nodeCap" = G.n + G.m + 1
  w_NONE : st.w "NONE" = G.n + G.m + 1
  cap_eq : st.cap = (G.n + G.m + 2) ^ 3
  len_src : st.wlen "src" = G.m
  len_dst : st.wlen "dst" = G.m
  len_w : st.vlen "w" = G.m
  len_head : st.wlen "head" = G.n
  len_enext : st.wlen "enext" = G.m
  len_reach : st.wlen "reach" = G.n
  len_settled : st.wlen "settled" = G.n
  len_dist : st.vlen "dist" = G.n
  len_item : st.wlen "item" = G.n + G.m + 1
  len_key : st.vlen "key" = G.n + G.m + 1
  len_rank : st.wlen "rank" = G.n + G.m + 1
  len_child : st.wlen "child" = G.n + G.m + 1
  len_next : st.wlen "next" = G.n + G.m + 1
  len_isRoot : st.wlen "isRoot" = G.n + G.m + 1
  len_pos : st.wlen "pos" = G.n
  len_roots : st.wlen "roots" = G.n + G.m + 1
  len_L : st.wlen "L" = G.n + G.m + 1
  len_A : st.wlen "A" = 2 * Nat.log 2 (G.n + G.m + 1) + 4
  src_eq : ∀ e : Fin G.m, st.wa "src" e.val = (G.src e).val
  dst_eq : ∀ e : Fin G.m, st.wa "dst" e.val = (G.dst e).val
  w_eq : ∀ e : Fin G.m, st.va "w" e.val = G.w e
  adj_rep : ∀ u : Fin G.n, AdjListRep st G (st.wa "head" u.val) (outEdges G u)

namespace GraphMem

theorem log_le (k : ℕ) : Nat.log 2 k ≤ k := by
  by_cases hk : k = 0
  · subst hk; simp
  · exact Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := Nat.log 2 k))
      (Nat.pow_log_le_self 2 hk) |>.le

theorem cap_bounds {G : Graph} {st : Memory} (gm : GraphMem G st) :
    3 < st.cap ∧
    G.n + G.m + 1 < st.cap ∧
    2 * Nat.log 2 (G.n + G.m + 1) + 4 < st.cap := by
  have hk : 1 ≤ G.n + G.m := by have := gm.n_pos; omega
  have hlog : Nat.log 2 (G.n + G.m + 1) ≤ G.n + G.m + 1 := log_le _
  have hpow : (G.n + G.m + 2) ^ 3 = (G.n + G.m + 2) * (G.n + G.m + 2) * (G.n + G.m + 2) := by
    ring
  rw [gm.cap_eq, hpow]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Any valid tree of size `≤ G.n + G.m` has `rank + 1 < maxRankCap`. -/
theorem rank_succ_lt_maxRankCap {G : Graph} {st : Memory} (gm : GraphMem G st)
    {isR : Bool} {t : HTree} (hv : HTree.Valid st isR t) (hsz : t.size ≤ G.n + G.m) :
    st.wa "rank" t.root + 1 < st.w "maxRankCap" := by
  have hr := hv.rank_le_two_log (hsz.trans (Nat.le_add_right _ 1))
  rw [gm.w_maxRankCap]
  omega

/-- Framing `GraphMem` across any state change that preserves static registers, lengths, and input/adj arrays. -/
theorem frame {G : Graph} {st st' : Memory} (gm : GraphMem G st)
    (hcap : st'.cap = st.cap)
    (hw : ∀ r ∈ (["n", "m", "logNM", "maxRankCap", "nodeCap", "NONE"] : List String), st'.w r = st.w r)
    (hwlen : ∀ a, st'.wlen a = st.wlen a)
    (hvlen : ∀ a, st'.vlen a = st.vlen a)
    (hwa : ∀ a ∈ (["src", "dst", "head", "enext"] : List String), ∀ i, st'.wa a i = st.wa a i)
    (hva : ∀ i, st'.va "w" i = st.va "w" i) :
    GraphMem G st' where
  n_pos := gm.n_pos
  w_n := (hw "n" (by simp)).trans gm.w_n
  w_m := (hw "m" (by simp)).trans gm.w_m
  w_logNM := (hw "logNM" (by simp)).trans gm.w_logNM
  w_maxRankCap := (hw "maxRankCap" (by simp)).trans gm.w_maxRankCap
  w_nodeCap := (hw "nodeCap" (by simp)).trans gm.w_nodeCap
  w_NONE := (hw "NONE" (by simp)).trans gm.w_NONE
  cap_eq := hcap.trans gm.cap_eq
  len_src := (hwlen "src").trans gm.len_src
  len_dst := (hwlen "dst").trans gm.len_dst
  len_w := (hvlen "w").trans gm.len_w
  len_head := (hwlen "head").trans gm.len_head
  len_enext := (hwlen "enext").trans gm.len_enext
  len_reach := (hwlen "reach").trans gm.len_reach
  len_settled := (hwlen "settled").trans gm.len_settled
  len_dist := (hvlen "dist").trans gm.len_dist
  len_item := (hwlen "item").trans gm.len_item
  len_key := (hvlen "key").trans gm.len_key
  len_rank := (hwlen "rank").trans gm.len_rank
  len_child := (hwlen "child").trans gm.len_child
  len_next := (hwlen "next").trans gm.len_next
  len_isRoot := (hwlen "isRoot").trans gm.len_isRoot
  len_pos := (hwlen "pos").trans gm.len_pos
  len_roots := (hwlen "roots").trans gm.len_roots
  len_L := (hwlen "L").trans gm.len_L
  len_A := (hwlen "A").trans gm.len_A
  src_eq e := (hwa "src" (by simp) e.val).trans (gm.src_eq e)
  dst_eq e := (hwa "dst" (by simp) e.val).trans (gm.dst_eq e)
  w_eq e := (hva e.val).trans (gm.w_eq e)
  adj_rep u := by
    rw [hwa "head" (by simp) u.val]
    have hrep := gm.adj_rep u
    generalize st.wa "head" u.val = ptr at hrep ⊢
    generalize outEdges G u = es at hrep ⊢
    induction es generalizing ptr with
    | nil => exact hrep
    | cons e rest ih =>
      rcases hrep with ⟨rfl, hrest⟩
      refine ⟨rfl, ?_⟩
      rw [hwa "enext" (by simp) e.val]
      exact ih _ hrest

end GraphMem

/-- A vertex is eligible (in the priority queue) iff discovered and not yet settled. -/
def Eligible (G : Graph) (st : Memory) (v : Fin G.n) : Prop :=
  st.wa "reach" v.val ≠ 0 ∧ st.wa "settled" v.val = 0

/-- All nodes in a forest `F`. -/
def forestNodes (F : List HTree) : List ℕ :=
  F.flatMap HTree.nodes

/-- Total hollow degree potential of a forest `F`: `∑_{t ∈ F} hollowDeg st t`. -/
def forestHollowDeg (st : Memory) (F : List HTree) : ℕ :=
  (F.map (HTree.hollowDeg st)).sum

/-- Total node count of a forest `F`. -/
def forestSize (F : List HTree) : ℕ :=
  (F.map HTree.size).sum

theorem length_forestNodes (F : List HTree) : (forestNodes F).length = forestSize F := by
  induction F with
  | nil => rfl
  | cons t rest ih =>
    simp only [forestNodes, forestSize] at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      HTree.length_nodes, ih]

theorem nodup_le_bound {ls : List ℕ} {B : ℕ} (hnd : ls.Nodup) (hlt : ∀ x ∈ ls, x < B) :
    ls.length ≤ B := by
  have hsub : ls.toFinset ⊆ Finset.range B := fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard
  exact hcard

/-- Decoded distance labels in `Memory` (`⊤` when `reach[v] = 0`, else `dist[v]`). -/
noncomputable def memLabels (G : Graph) (st : Memory) : DistLabels G :=
  fun v => st.label v.val

/-- Decoded settled vertex set in `Memory`. -/
def memClosed (G : Graph) (st : Memory) : Set (Fin G.n) :=
  {v : Fin G.n | st.wa "settled" v.val ≠ 0}

theorem eligible_iff_pending {G : Graph} {st : Memory} {v : Fin G.n} :
    Eligible G st v ↔ Pending (memClosed G st) (memLabels G st) v := by
  simp only [Eligible, Pending, memClosed, Set.mem_ofPred_eq, not_not, memLabels, State.label]
  constructor
  · rintro ⟨hr, hs⟩
    exact ⟨hs, by simp [hr]⟩
  · rintro ⟨hs, hne⟩
    refine ⟨?_, hs⟩
    intro hr
    simp [hr] at hne

/-- Full Hollow Heap invariant between priority-queue operations. -/
structure HeapInv (G : Graph) (st : Memory) (F : List HTree) : Prop where
  nextFree_le : st.w "nextFree" ≤ G.n + G.m
  rootsLen_eq : st.w "rootsLen" = F.length
  roots_eq : ∀ (i : ℕ) (hi : i < F.length), st.wa "roots" i = (F[i]).root
  trees_valid : ∀ t ∈ F, HTree.Valid st true t
  roots_full : ∀ t ∈ F, st.wa "item" t.root ≠ st.w "NONE"
  nodup : (forestNodes F).Nodup
  A_empty : ∀ i < st.w "maxRankCap", st.wa "A" i = st.w "NONE"
  node_item : ∀ u ∈ forestNodes F,
    st.wa "item" u = st.w "NONE" ∨
    ∃ v : Fin G.n, st.wa "item" u = v.val ∧ Eligible G st v ∧
      st.wa "pos" v.val = u ∧ st.va "key" u = st.va "dist" v.val
  elig_pos : ∀ v : Fin G.n, Eligible G st v →
    st.wa "pos" v.val ∈ forestNodes F ∧ st.wa "item" (st.wa "pos" v.val) = v.val
  not_elig_pos : ∀ v : Fin G.n, ¬ Eligible G st v → st.wa "pos" v.val = st.w "NONE"
  min_spec : (F = [] ∧ st.w "minIdx" = st.w "NONE") ∨
    (∃ t ∈ F, t.root = st.w "minIdx" ∧ ∀ t' ∈ F, st.va "key" t.root ≤ st.va "key" t'.root)

namespace HeapInv

theorem forestNodes_lt {G : Graph} {st : Memory} {F : List HTree} (hi : HeapInv G st F)
    {u : ℕ} (hu : u ∈ forestNodes F) : u < st.w "nextFree" := by
  simp only [forestNodes, List.mem_flatMap] at hu
  obtain ⟨t, ht, hut⟩ := hu
  exact (hi.trees_valid t ht).mem_lt hut

theorem forestSize_le_nextFree {G : Graph} {st : Memory} {F : List HTree} (hi : HeapInv G st F) :
    forestSize F ≤ st.w "nextFree" := by
  rw [← length_forestNodes]
  exact nodup_le_bound hi.nodup (fun u hu => hi.forestNodes_lt hu)

theorem length_le_forestSize (F : List HTree) : F.length ≤ forestSize F := by
  induction F with
  | nil => simp [forestSize]
  | cons t rest ih =>
    simp only [List.length_cons, forestSize, List.map_cons, List.sum_cons] at ih ⊢
    have := t.size_pos
    omega

theorem rootsLen_le_nextFree {G : Graph} {st : Memory} {F : List HTree} (hi : HeapInv G st F) :
    F.length ≤ st.w "nextFree" :=
  (length_le_forestSize F).trans hi.forestSize_le_nextFree

theorem tree_size_le_nextFree {G : Graph} {st : Memory} {F : List HTree} (hi : HeapInv G st F)
    {t : HTree} (ht : t ∈ F) : t.size ≤ st.w "nextFree" := by
  have h1 : t.size ≤ forestSize F := by
    exact List.le_sum_of_mem (List.mem_map_of_mem ht)
  exact h1.trans hi.forestSize_le_nextFree

/-- When `minIdx = NONE`, no vertex is eligible. -/
theorem no_eligible_of_min_none {G : Graph} {st : Memory} {F : List HTree}
    (gm : GraphMem G st) (hi : HeapInv G st F)
    (hnone : st.w "minIdx" = st.w "NONE") (v : Fin G.n) : ¬ Eligible G st v := by
  intro hel
  have hpos := (hi.elig_pos v hel).1
  rcases hi.min_spec with ⟨rfl, _⟩ | ⟨t, ht, hroot, _⟩
  · simp [forestNodes] at hpos
  · have hlt : t.root < st.w "nextFree" := (hi.trees_valid t ht).mem_lt t.root_mem_nodes
    have := hi.nextFree_le
    rw [hroot, hnone, gm.w_NONE] at hlt
    omega

/-- When `minIdx ≠ NONE`, `minIdx` points to a full root whose vertex minimizes `dist` among all
    eligible vertices. -/
theorem min_is_global_min {G : Graph} {st : Memory} {F : List HTree}
    (gm : GraphMem G st) (hi : HeapInv G st F)
    (hne : st.w "minIdx" ≠ st.w "NONE") :
    st.w "minIdx" < st.w "nextFree" ∧
    ∃ (t : HTree) (u : Fin G.n),
      t ∈ F ∧ t.root = st.w "minIdx" ∧
      st.wa "item" (st.w "minIdx") = u.val ∧
      Eligible G st u ∧
      st.wa "pos" u.val = st.w "minIdx" ∧
      st.va "key" (st.w "minIdx") = st.va "dist" u.val ∧
      ∀ v : Fin G.n, Eligible G st v → st.va "dist" u.val ≤ st.va "dist" v.val := by
  rcases hi.min_spec with ⟨_, hnone⟩ | ⟨t, ht, hroot, hmin⟩
  · exact (hne hnone).elim
  · have hmem : t.root ∈ forestNodes F :=
      List.mem_flatMap.mpr ⟨t, ht, t.root_mem_nodes⟩
    have hlt : st.w "minIdx" < st.w "nextFree" := hroot ▸ hi.forestNodes_lt hmem
    have hfull : st.wa "item" t.root ≠ st.w "NONE" := hi.roots_full t ht
    rcases hi.node_item t.root hmem with hhol | ⟨u, hitem, hel, hpos, hkey⟩
    · exact (hfull hhol).elim
    · refine ⟨hlt, t, u, ht, hroot, hroot ▸ hitem, hel, hroot ▸ hpos, hroot ▸ hkey, ?_⟩
      intro v hv
      obtain ⟨hvp_mem, hvp_item⟩ := hi.elig_pos v hv
      have hvp_ne : st.wa "item" (st.wa "pos" v.val) ≠ st.w "NONE" := by
        rw [hvp_item, gm.w_NONE]; have := v.isLt; omega
      rcases hi.node_item (st.wa "pos" v.val) hvp_mem with hhol | ⟨v', hv'item, _, _, hv'key⟩
      · exact (hvp_ne hhol).elim
      · have hvv' : v' = v := Fin.ext (hv'item.symm.trans hvp_item)
        subst hvv'
        simp only [forestNodes, List.mem_flatMap] at hvp_mem
        obtain ⟨t', ht', hpt'⟩ := hvp_mem
        have h1 : st.va "key" t.root ≤ st.va "key" t'.root := hmin t' ht'
        have h2 : st.va "key" t'.root ≤ st.va "key" (st.wa "pos" v'.val) :=
          (hi.trees_valid t' ht').key_le_mem hpt'
        rw [← hkey, ← hv'key]
        exact h1.trans h2

end HeapInv

end HollowSSSP
