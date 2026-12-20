import Submission.Execution
import Mathlib.Data.Nat.Log

/-!
Inductive ghost-tree model (`HTree`) for the Multi-Root One-Parent Hollow Heap,
linking flat `Frontier.RAM` arrays (`item`, `key`, `rank`, `child`, `next`, `isRoot`)
to an acyclic forest, proving:
- pure-Nat subtree size lower bound `2^(r/2) ≤ t.size` and rank cap `r ≤ 2 * Nat.log 2 N + 1`
- heap-order transitivity `key[root] ≤ key[u]` for every descendant `u`
- exact `hollowDeg` potential accounting
- tree surgery for `link` and `decreaseKey`
-/

namespace HollowSSSP

open Frontier Frontier.RAM
open scoped NNReal

/-- Inductive ghost representation of a single tree in the Hollow Heap forest. -/
inductive HTree where
  | node (id : ℕ) (children : List HTree) : HTree

namespace HTree

def root : HTree → ℕ
  | .node id _ => id

@[simp] theorem root_node (id : ℕ) (cs : List HTree) : (HTree.node id cs).root = id := rfl

def children : HTree → List HTree
  | .node _ cs => cs

@[simp] theorem children_node (id : ℕ) (cs : List HTree) : (HTree.node id cs).children = cs := rfl

/-- All node IDs in the tree (pre-order). -/
def nodes : HTree → List ℕ
  | .node id cs => id :: cs.flatMap nodes

/-- Number of nodes in the tree. -/
def size : HTree → ℕ
  | .node _ cs => 1 + (cs.map size).sum

theorem length_nodes (t : HTree) : t.nodes.length = t.size := by
  match t with
  | .node id cs =>
    simp only [nodes, size, List.length_cons, List.length_flatMap]
    suffices h : cs.map (fun c => c.nodes.length) = cs.map size by rw [h]; omega
    exact List.map_congr_left fun c _ => length_nodes c

theorem root_mem_nodes (t : HTree) : t.root ∈ t.nodes := by
  cases t; simp [root, nodes]

theorem size_pos (t : HTree) : 1 ≤ t.size := by
  cases t; simp [size]

/-- Exact sum of child counts of all hollow nodes in the tree. -/
def hollowDeg (st : Memory) : HTree → ℕ
  | .node id cs =>
    (if st.wa "item" id = st.w "NONE" then cs.length else 0) +
    (cs.map (hollowDeg st)).sum

/-- Singly-linked child list representation via `next` pointers terminated by `NONE`. -/
def ChildListRep (st : Memory) : ℕ → List ℕ → Prop
  | ptr, [] => ptr = st.w "NONE"
  | ptr, c :: rest => ptr = c ∧ c < st.w "nextFree" ∧ ChildListRep st (st.wa "next" c) rest

/-- Well-formedness of a ghost tree `t` in memory `st`, with root flag `isR`. -/
def Valid (st : Memory) (isR : Bool) : HTree → Prop
  | .node id cs =>
    id < st.w "nextFree" ∧
    st.wa "isRoot" id = (if isR then 1 else 0) ∧
    ChildListRep st (st.wa "child" id) (cs.map HTree.root) ∧
    (∀ c ∈ cs, st.va "key" id ≤ st.va "key" c.root) ∧
    (if st.wa "item" id ≠ st.w "NONE" then
        cs.map (fun c => st.wa "rank" c.root) = (List.range (st.wa "rank" id)).reverse
     else
        cs.map (fun c => st.wa "rank" c.root) = (List.range (st.wa "rank" id)).reverse ∨
        (3 ≤ st.wa "rank" id ∧
          cs.map (fun c => st.wa "rank" c.root) = [st.wa "rank" id - 1, st.wa "rank" id - 2])) ∧
    (∀ c ∈ cs, Valid st false c)

/-- Every node in a valid tree has `id < nextFree`. -/
theorem Valid.mem_lt {st : Memory} {isR : Bool} {t : HTree} (hv : Valid st isR t)
    {u : ℕ} (hu : u ∈ t.nodes) : u < st.w "nextFree" := by
  match t with
  | .node id cs =>
    simp only [Valid] at hv
    rcases hv with ⟨hid, _, _, _, _, hcs⟩
    simp only [nodes, List.mem_cons, List.mem_flatMap] at hu
    rcases hu with rfl | ⟨c, hc, huc⟩
    · exact hid
    · exact (hcs c hc).mem_lt huc

/-- Heap order transitivity: the root's key is ≤ every descendant's key. -/
theorem Valid.key_le_mem {st : Memory} {isR : Bool} {t : HTree} (hv : Valid st isR t)
    {u : ℕ} (hu : u ∈ t.nodes) : st.va "key" t.root ≤ st.va "key" u := by
  match t with
  | .node id cs =>
    simp only [Valid] at hv
    rcases hv with ⟨_, _, _, hkey, _, hcs⟩
    simp only [root, nodes, List.mem_cons, List.mem_flatMap] at hu ⊢
    rcases hu with rfl | ⟨c, hc, huc⟩
    · exact le_rfl
    · exact (hkey c hc).trans ((hcs c hc).key_le_mem huc)

/-- Pure-Nat helper: `(List.range (k + 2)).reverse` starts with `(k + 1) :: k :: ...`. -/
theorem range_reverse_succ_succ (k : ℕ) :
    (List.range (k + 2)).reverse = (k + 1) :: k :: (List.range k).reverse := by
  rw [List.range_succ, List.reverse_append, List.range_succ, List.reverse_append]
  simp

/-- Pure-Nat exponential lower bound on subtree size: `2 ^ (rank[root] / 2) ≤ t.size`.
    Zero golden ratio, zero `Real.log` needed! -/
theorem Valid.size_ge_pow_half {st : Memory} {isR : Bool} {t : HTree} (hv : Valid st isR t) :
    2 ^ (st.wa "rank" t.root / 2) ≤ t.size := by
  match t with
  | .node id cs =>
    simp only [Valid] at hv
    rcases hv with ⟨_, _, _, _, hrank, hcs⟩
    simp only [root, size]
    generalize hr : st.wa "rank" id = r at hrank ⊢
    match r with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have htwo : ∃ c1 c2 rest, cs = c1 :: c2 :: rest ∧
          st.wa "rank" c1.root = k + 1 ∧ st.wa "rank" c2.root = k := by
        have hcase : cs.map (fun c => st.wa "rank" c.root) = (List.range (k + 2)).reverse ∨
            (3 ≤ k + 2 ∧ cs.map (fun c => st.wa "rank" c.root) = [k + 1, k]) := by
          split_ifs at hrank
          · exact Or.inl hrank
          · exact hrank
        rcases hcase with hfull | ⟨_, hhol⟩
        · rw [range_reverse_succ_succ] at hfull
          cases cs with
          | nil => simp at hfull
          | cons c1 tl1 =>
            cases tl1 with
            | nil => simp at hfull
            | cons c2 rest =>
              simp only [List.map_cons, List.cons.injEq] at hfull
              exact ⟨c1, c2, rest, rfl, hfull.1, hfull.2.1⟩
        · cases cs with
          | nil => simp at hhol
          | cons c1 tl1 =>
            cases tl1 with
            | nil => simp at hhol
            | cons c2 rest =>
              simp only [List.map_cons, List.cons.injEq] at hhol
              exact ⟨c1, c2, rest, rfl, hhol.1, hhol.2.1⟩
      obtain ⟨c1, c2, rest, rfl, hr1, hr2⟩ := htwo
      have h1 := (hcs c1 (by simp)).size_ge_pow_half
      have h2 := (hcs c2 (by simp)).size_ge_pow_half
      rw [hr1] at h1
      rw [hr2] at h2
      have hmono : 2 ^ (k / 2) ≤ 2 ^ ((k + 1) / 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow : 2 ^ ((k + 2) / 2) = 2 ^ (k / 2) + 2 ^ (k / 2) := by
        have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
        rw [hdiv, pow_succ, mul_two]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Corollary: any valid tree whose size is at most `N` has `rank[root] ≤ 2 * Nat.log 2 N + 1`. -/
theorem Valid.rank_le_two_log {st : Memory} {isR : Bool} {t : HTree} (hv : Valid st isR t)
    {N : ℕ} (hsize : t.size ≤ N) :
    st.wa "rank" t.root ≤ 2 * Nat.log 2 N + 1 := by
  have hpow : 2 ^ (st.wa "rank" t.root / 2) ≤ N := hv.size_ge_pow_half.trans hsize
  have hlog : st.wa "rank" t.root / 2 ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by norm_num) hpow
  omega

/-- Full nodes of rank `r` have `cs.length = r`; hollow nodes have `cs.length ≤ r`. -/
theorem Valid.children_length_le_rank {st : Memory} {isR : Bool} {t : HTree} (hv : Valid st isR t) :
    t.children.length ≤ st.wa "rank" t.root := by
  cases t with
  | node id cs =>
    simp only [Valid] at hv
    rcases hv with ⟨_, _, _, _, hrank, _⟩
    simp only [children, root]
    split_ifs at hrank
    · have := congrArg List.length hrank
      simpa using this.le
    · rcases hrank with h1 | ⟨h3, h2⟩
      · have := congrArg List.length h1
        simpa using this.le
      · have := congrArg List.length h2
        simp only [List.length_map, List.length_cons, List.length_nil] at this
        omega

/-- Full nodes have exact child count `cs.length = rank[root]`. -/
theorem Valid.children_length_of_full {st : Memory} {isR : Bool} {t : HTree} (hv : Valid st isR t)
    (hfull : st.wa "item" t.root ≠ st.w "NONE") :
    t.children.length = st.wa "rank" t.root := by
  cases t with
  | node id cs =>
    simp only [Valid] at hv
    rcases hv with ⟨_, _, _, _, hrank, _⟩
    simp only [root] at hfull
    split_ifs at hrank
    have := congrArg List.length hrank
    simpa [children, root] using this

/-- Any full node with `rank ≥ 3` has at least 2 children `c1, c2` with remaining `tail` of ranks
    `(List.range (r - 2)).reverse`. -/
theorem Valid.split_full_ge_three {st : Memory} {isR : Bool} {id : ℕ} {cs : List HTree}
    (hv : Valid st isR (.node id cs))
    (hfull : st.wa "item" id ≠ st.w "NONE") (hge : 3 ≤ st.wa "rank" id) :
    ∃ c1 c2 tail, cs = c1 :: c2 :: tail ∧
      st.wa "rank" c1.root = st.wa "rank" id - 1 ∧
      st.wa "rank" c2.root = st.wa "rank" id - 2 ∧
      tail.map (fun c => st.wa "rank" c.root) = (List.range (st.wa "rank" id - 2)).reverse := by
  simp only [Valid] at hv
  rcases hv with ⟨_, _, _, _, hrank, _⟩
  split_ifs at hrank
  obtain ⟨k, hk⟩ : ∃ k, st.wa "rank" id = k + 2 := ⟨st.wa "rank" id - 2, by omega⟩
  rw [hk, range_reverse_succ_succ] at hrank
  cases cs with
  | nil => simp at hrank
  | cons c1 tl1 =>
    cases tl1 with
    | nil => simp at hrank
    | cons c2 tail =>
      simp only [List.map_cons, List.cons.injEq] at hrank
      refine ⟨c1, c2, tail, rfl, ?_, ?_, ?_⟩
      · omega
      · omega
      · rw [hk]; simpa using hrank.2.2

/-- Every non-root node in a valid tree has `isRoot = 0`. -/
theorem Valid.isRoot_of_mem {st : Memory} {isR : Bool} {t : HTree} (hv : Valid st isR t)
    (hnd : t.nodes.Nodup) {u : ℕ} (hu : u ∈ t.nodes) :
    st.wa "isRoot" u = (if isR ∧ u = t.root then 1 else 0) := by
  match t with
  | .node id cs =>
    simp only [Valid] at hv
    rcases hv with ⟨_, hrflag, _, _, _, hcs⟩
    simp only [nodes, List.nodup_cons] at hnd
    simp only [root, nodes, List.mem_cons, List.mem_flatMap] at hu ⊢
    rcases hu with rfl | ⟨c, hc, huc⟩
    · cases isR <;> simp [hrflag]
    · have hne : u ≠ id := by
        intro heq; subst heq; exact hnd.1 (List.mem_flatMap.mpr ⟨c, hc, huc⟩)
      have hsub := (hcs c hc).isRoot_of_mem ((List.nodup_flatMap.mp hnd.2).1 c hc) huc
      simp only [hne, and_false, ite_false]
      simpa using hsub

/-! ### Frame lemmas for `ChildListRep`, `Valid`, and `hollowDeg` -/

theorem ChildListRep.congr {st st' : Memory} {ptr : ℕ} {ls : List ℕ}
    (h : ChildListRep st ptr ls)
    (hnone : st'.w "NONE" = st.w "NONE")
    (hnf : st.w "nextFree" ≤ st'.w "nextFree")
    (hnext : ∀ c ∈ ls, st'.wa "next" c = st.wa "next" c) :
    ChildListRep st' ptr ls := by
  induction ls generalizing ptr with
  | nil => exact h.trans hnone.symm
  | cons c rest ih =>
    rcases h with ⟨rfl, hlt, hrest⟩
    refine ⟨rfl, Nat.lt_of_lt_of_le hlt hnf, ?_⟩
    rw [hnext ptr (by simp)]
    exact ih hrest (fun x hx => hnext x (by simp [hx]))

/-- If two memory states agree on all heap fields of all nodes in `t` (plus `NONE` and `nextFree ≤`),
    and `t.nodes.Nodup`, then `Valid` is preserved even if `next[t.root]` changes! -/
theorem Valid.congr {st st' : Memory} {isR : Bool} {t : HTree}
    (hv : Valid st isR t) (hnd : t.nodes.Nodup)
    (hnone : st'.w "NONE" = st.w "NONE")
    (hnf : st.w "nextFree" ≤ st'.w "nextFree")
    (hisR : ∀ u ∈ t.nodes, st'.wa "isRoot" u = st.wa "isRoot" u)
    (hitem : ∀ u ∈ t.nodes, st'.wa "item" u = st.wa "item" u)
    (hkey : ∀ u ∈ t.nodes, st'.va "key" u = st.va "key" u)
    (hrank : ∀ u ∈ t.nodes, st'.wa "rank" u = st.wa "rank" u)
    (hchild : ∀ u ∈ t.nodes, st'.wa "child" u = st.wa "child" u)
    (hnext : ∀ u ∈ t.nodes, u ≠ t.root → st'.wa "next" u = st.wa "next" u) :
    Valid st' isR t := by
  match t with
  | .node id cs =>
    simp only [Valid] at hv ⊢
    rcases hv with ⟨hid, hrflag, hcl, hk, hrk, hcs⟩
    simp only [nodes, List.nodup_cons] at hnd
    rcases hnd with ⟨hid_not_in, hflat_nd⟩
    have hid_mem : id ∈ (HTree.node id cs).nodes := by simp [nodes]
    have hcmem : ∀ c ∈ cs, ∀ u ∈ c.nodes, u ∈ (HTree.node id cs).nodes := by
      intro c hc u hu
      simp only [nodes, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨c, hc, hu⟩
    have hcroot_mem : ∀ c ∈ cs, c.root ∈ (HTree.node id cs).nodes :=
      fun c hc => hcmem c hc c.root c.root_mem_nodes
    have hnot_id : ∀ c ∈ cs, ∀ u ∈ c.nodes, u ≠ id := by
      intro c hc u hu heq
      subst heq
      exact hid_not_in (List.mem_flatMap.mpr ⟨c, hc, hu⟩)
    have hc_nd : ∀ c ∈ cs, c.nodes.Nodup := by
      intro c hc
      exact (List.nodup_flatMap.mp hflat_nd).1 c hc
    refine ⟨Nat.lt_of_lt_of_le hid hnf, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hisR id hid_mem]; exact hrflag
    · rw [hchild id hid_mem]
      refine hcl.congr hnone hnf ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact hnext c.root (hcroot_mem c hc) (hnot_id c hc c.root c.root_mem_nodes)
    · intro c hc
      rw [hkey id hid_mem, hkey c.root (hcroot_mem c hc)]
      exact hk c hc
    · rw [hitem id hid_mem, hnone, hrank id hid_mem]
      have hmap : cs.map (fun c => st'.wa "rank" c.root) = cs.map (fun c => st.wa "rank" c.root) :=
        List.map_congr_left (fun c hc => hrank c.root (hcroot_mem c hc))
      rw [hmap]
      exact hrk
    · intro c hc
      exact (hcs c hc).congr (hc_nd c hc) hnone hnf
        (fun u hu => hisR u (hcmem c hc u hu))
        (fun u hu => hitem u (hcmem c hc u hu))
        (fun u hu => hkey u (hcmem c hc u hu))
        (fun u hu => hrank u (hcmem c hc u hu))
        (fun u hu => hchild u (hcmem c hc u hu))
        (fun u hu _ => hnext u (hcmem c hc u hu) (hnot_id c hc u hu))

theorem hollowDeg_congr {st st' : Memory} {t : HTree}
    (hnone : st'.w "NONE" = st.w "NONE")
    (hitem : ∀ u ∈ t.nodes, st'.wa "item" u = st.wa "item" u) :
    hollowDeg st' t = hollowDeg st t := by
  match t with
  | .node id cs =>
    simp only [hollowDeg]
    have h1 : st'.wa "item" id = st.wa "item" id := hitem id (by simp [nodes])
    rw [h1, hnone]
    congr 1
    suffices h : cs.map (hollowDeg st') = cs.map (hollowDeg st) by rw [h]
    refine List.map_congr_left fun c hc => hollowDeg_congr hnone fun u hu => ?_
    exact hitem u (by simp only [nodes, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨c, hc, hu⟩)

/-- Updating the key of the root of a valid tree to a smaller-or-equal value preserves `Valid`. -/
theorem Valid.decrease_root_key {st : Memory} {isR : Bool} {t : HTree} {k : ℝ≥0}
    (hv : Valid st isR t) (hnd : t.nodes.Nodup) (hle : k ≤ st.va "key" t.root) :
    Valid (st.storeV "key" t.root k) isR t := by
  cases t with
  | node id cs =>
    simp only [Valid] at hv ⊢
    rcases hv with ⟨hid, hrflag, hcl, hk, hrk, hcs⟩
    simp only [nodes, List.nodup_cons] at hnd
    rcases hnd with ⟨hid_not_in, hflat_nd⟩
    have hnot_id : ∀ c ∈ cs, ∀ u ∈ c.nodes, u ≠ id := by
      intro c hc u hu heq; subst heq
      exact hid_not_in (List.mem_flatMap.mpr ⟨c, hc, hu⟩)
    refine ⟨hid, hrflag, hcl.congr rfl le_rfl (fun _ _ => rfl), ?_, hrk, ?_⟩
    · intro c hc
      have hne : c.root ≠ id := hnot_id c hc c.root c.root_mem_nodes
      simpa [State.storeV, hne] using hle.trans (hk c hc)
    · intro c hc
      exact (hcs c hc).congr ((List.nodup_flatMap.mp hflat_nd).1 c hc) rfl le_rfl
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun u hu => by simp [State.storeV, hnot_id c hc u hu])
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- Changing `isRoot[t.root]` from `0` to `1` turns a valid child tree into a valid root tree. -/
theorem Valid.promote_root {st : Memory} {t : HTree} (hv : Valid st false t) (hnd : t.nodes.Nodup) :
    Valid (st.storeW "isRoot" t.root 1) true t := by
  cases t with
  | node id cs =>
    simp only [Valid] at hv ⊢
    rcases hv with ⟨hid, _, hcl, hk, hrk, hcs⟩
    simp only [nodes, List.nodup_cons] at hnd
    rcases hnd with ⟨hid_not_in, hflat_nd⟩
    have hnot_id : ∀ c ∈ cs, ∀ u ∈ c.nodes, u ≠ id := by
      intro c hc u hu heq; subst heq
      exact hid_not_in (List.mem_flatMap.mpr ⟨c, hc, hu⟩)
    refine ⟨hid, by simp [State.storeW], hcl.congr rfl le_rfl (fun _ _ => rfl), hk, hrk, ?_⟩
    intro c hc
    exact (hcs c hc).congr ((List.nodup_flatMap.mp hflat_nd).1 c hc) rfl le_rfl
      (fun u hu => by simp [State.storeW, hnot_id c hc u hu])
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- Linking two valid full roots `tx`, `ty` of equal rank `rx` when `key[tx.root] ≤ key[ty.root]`. -/
theorem Valid.link_left {st : Memory} {tx ty : HTree}
    (hvx : Valid st true tx) (hvy : Valid st true ty)
    (hnd : (tx.nodes ++ ty.nodes).Nodup)
    (hfx : st.wa "item" tx.root ≠ st.w "NONE")
    (hreq : st.wa "rank" ty.root = st.wa "rank" tx.root)
    (hkle : st.va "key" tx.root ≤ st.va "key" ty.root) :
    let st' := (((st.storeW "next" ty.root (st.wa "child" tx.root)).storeW "child" tx.root ty.root).storeW
      "isRoot" ty.root 0).storeW "rank" tx.root (st.wa "rank" tx.root + 1)
    Valid st' true (.node tx.root (ty :: tx.children)) := by
  cases tx with
  | node x csx =>
    cases ty with
    | node y csy =>
      simp only [Valid] at hvx hvy
      rcases hvx with ⟨hx_lt, hx_r, hx_cl, hx_k, hx_rk, hx_cs⟩
      rcases hvy with ⟨hy_lt, _, hy_cl, hy_k, hy_rk, hy_cs⟩
      simp only [root_node, children_node] at hfx hreq hkle ⊢
      have hnd_x : (HTree.node x csx).nodes.Nodup := (List.nodup_append.mp hnd).1
      have hnd_y : (HTree.node y csy).nodes.Nodup := (List.nodup_append.mp hnd).2.1
      have hdisj : ∀ u ∈ (HTree.node x csx).nodes, u ∉ (HTree.node y csy).nodes := by
        intro u hu hty
        exact (List.nodup_append.mp hnd).2.2 u hu u hty rfl
      have hxy : x ≠ y := fun h => hdisj x (by simp [nodes]) (by simp [nodes, h])
      have hnd_x' : x ∉ csx.flatMap nodes ∧ (csx.flatMap nodes).Nodup := by
        simpa [nodes, List.nodup_cons] using hnd_x
      have hnd_y' : y ∉ csy.flatMap nodes ∧ (csy.flatMap nodes).Nodup := by
        simpa [nodes, List.nodup_cons] using hnd_y
      have hx_not_csx : ∀ c ∈ csx, ∀ u ∈ c.nodes, u ≠ x := by
        intro c hc u hu heq; rw [heq] at hu
        exact hnd_x'.1 (List.mem_flatMap.mpr ⟨c, hc, hu⟩)
      have hy_not_csx : ∀ c ∈ csx, ∀ u ∈ c.nodes, u ≠ y := by
        intro c hc u hu heq; rw [heq] at hu
        exact hdisj y (by simp only [nodes, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨c, hc, hu⟩)
          (by simp [nodes])
      have hy_not_csy : ∀ c ∈ csy, ∀ u ∈ c.nodes, u ≠ y := by
        intro c hc u hu heq; rw [heq] at hu
        exact hnd_y'.1 (List.mem_flatMap.mpr ⟨c, hc, hu⟩)
      have hx_not_csy : ∀ c ∈ csy, ∀ u ∈ c.nodes, u ≠ x := by
        intro c hc u hu heq; rw [heq] at hu
        exact hdisj x (by simp [nodes])
          (by simp only [nodes, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨c, hc, hu⟩)
      let st' := (((st.storeW "next" y (st.wa "child" x)).storeW "child" x y).storeW
        "isRoot" y 0).storeW "rank" x (st.wa "rank" x + 1)
      change Valid st' true (node x (node y csy :: csx))
      have hst'_cl : ChildListRep st' (st'.wa "child" x) (y :: csx.map HTree.root) := by
        refine ⟨by simp [st', State.storeW], by simpa [st', State.storeW] using hy_lt, ?_⟩
        have hnxt : st'.wa "next" y = st.wa "child" x := by simp [st', State.storeW]
        rw [hnxt]
        refine hx_cl.congr rfl le_rfl ?_
        intro c hc
        rw [List.mem_map] at hc
        obtain ⟨t, ht, rfl⟩ := hc
        simp [st', State.storeW, hy_not_csx t ht t.root t.root_mem_nodes]
      have hty_valid : Valid st' false (node y csy) := by
        simp only [Valid]
        refine ⟨hy_lt, by simp [st', State.storeW], ?_, hy_k, ?_, ?_⟩
        · have hcy : st'.wa "child" y = st.wa "child" y := by simp [st', State.storeW, Ne.symm hxy]
          rw [hcy]
          refine hy_cl.congr rfl le_rfl ?_
          intro c hc
          rw [List.mem_map] at hc
          obtain ⟨t, ht, rfl⟩ := hc
          simp [st', State.storeW, hy_not_csy t ht t.root t.root_mem_nodes]
        · have hiy : st'.wa "item" y = st.wa "item" y := rfl
          have hny : st'.w "NONE" = st.w "NONE" := rfl
          have hry : st'.wa "rank" y = st.wa "rank" y := by simp [st', State.storeW, Ne.symm hxy]
          have hmap : csy.map (fun c => st'.wa "rank" c.root) = csy.map (fun c => st.wa "rank" c.root) :=
            List.map_congr_left fun c hc => by simp [st', State.storeW, hx_not_csy c hc c.root c.root_mem_nodes]
          rw [hiy, hny, hry, hmap]
          exact hy_rk
        · intro c hc
          exact (hy_cs c hc).congr ((List.nodup_flatMap.mp hnd_y'.2).1 c hc) rfl le_rfl
            (fun u hu => by simp [st', State.storeW, hy_not_csy c hc u hu])
            (fun _ _ => rfl) (fun _ _ => rfl)
            (fun u hu => by simp [st', State.storeW, hx_not_csy c hc u hu])
            (fun u hu => by simp [st', State.storeW, hx_not_csy c hc u hu])
            (fun u hu _ => by simp [st', State.storeW, hy_not_csy c hc u hu])
      simp only [Valid]
      refine ⟨hx_lt, by simp [st', State.storeW, hxy, hx_r], ?_, ?_, ?_, ?_⟩
      · simpa [List.map_cons] using hst'_cl
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hkle
        · exact hx_k c hc'
      · have hfx' : st'.wa "item" x ≠ st'.w "NONE" := hfx
        split_ifs
        split_ifs at hx_rk
        simp only [List.map_cons, root_node]
        have hrx' : st'.wa "rank" x = st.wa "rank" x + 1 := by simp [st', State.storeW]
        have hry' : st'.wa "rank" y = st.wa "rank" x := by
          simp [st', State.storeW, Ne.symm hxy, hreq]
        have hmap : csx.map (fun c => st'.wa "rank" c.root) = csx.map (fun c => st.wa "rank" c.root) :=
          List.map_congr_left fun c hc => by simp [st', State.storeW, hx_not_csx c hc c.root c.root_mem_nodes]
        rw [hrx', hry', hmap, hx_rk, List.range_succ, List.reverse_append]
        simp
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hty_valid
        · exact (hx_cs c hc').congr ((List.nodup_flatMap.mp hnd_x'.2).1 c hc') rfl le_rfl
            (fun u hu => by simp [st', State.storeW, hy_not_csx c hc' u hu])
            (fun _ _ => rfl) (fun _ _ => rfl)
            (fun u hu => by simp [st', State.storeW, hx_not_csx c hc' u hu])
            (fun u hu => by simp [st', State.storeW, hx_not_csx c hc' u hu])
            (fun u hu _ => by simp [st', State.storeW, hy_not_csx c hc' u hu])

end HTree

end HollowSSSP
