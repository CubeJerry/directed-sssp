import Frontier.Spec

/-!
Pure graph-theoretic Dijkstra distance invariants and settled-vertex cardinality bounds
for `Frontier.Graph`.
-/

namespace HollowSSSP

open Frontier
open scoped ENNReal NNReal

abbrev DistLabels (G : Graph) := Fin G.n → ℝ≥0∞

/-- Standard Dijkstra invariant on a closed (settled) vertex set and current tentative labels. -/
structure DijkstraInv {G : Graph} (s : Fin G.n) (closed : Set (Fin G.n)) (d : DistLabels G) : Prop where
  source : d s = 0
  upper : ∀ v, G.dist s v ≤ d v
  exactClosed : ∀ v ∈ closed, d v = G.dist s v
  relaxed : ∀ e, G.src e ∈ closed → d (G.dst e) ≤ d (G.src e) + G.w e

/-- A vertex is pending (in the priority queue) iff it is not closed and has a finite label. -/
def Pending {G : Graph} (closed : Set (Fin G.n)) (d : DistLabels G) (v : Fin G.n) : Prop :=
  v ∉ closed ∧ d v ≠ ⊤

noncomputable def initLabels {G : Graph} (s : Fin G.n) : DistLabels G :=
  fun v => if v = s then 0 else ⊤

theorem init_dijkstraInv {G : Graph} (s : Fin G.n) : DijkstraInv s ∅ (initLabels s) where
  source := by simp [initLabels]
  upper := by
    intro v
    by_cases h : v = s
    · subst h; simp [initLabels]
    · simp [initLabels, h]
  exactClosed := by simp
  relaxed := by simp

/-- Every walk starting inside `closed` and ending outside `closed` has a first exit edge. -/
theorem walk_exists_exit {G : Graph} {u v : Fin G.n} {p : List (Fin G.m)}
    (hp : G.IsWalk u v p) (closed : Set (Fin G.n)) (hu : u ∈ closed) (hv : v ∉ closed) :
    ∃ l e r, p = l ++ e :: r ∧ G.IsWalk u (G.src e) l ∧ G.src e ∈ closed ∧ G.dst e ∉ closed := by
  induction hp with
  | nil u => exact (hv hu).elim
  | @cons e v rest hrest ih =>
    by_cases hd : G.dst e ∈ closed
    · obtain ⟨l, e', r, rfl, hl, hsrc, hdst⟩ := ih hd hv
      exact ⟨e :: l, e', r, rfl, Graph.IsWalk.cons hl, hsrc, hdst⟩
    · exact ⟨[], e, rest, rfl, Graph.IsWalk.nil _, hu, hd⟩

/-- Extracting a pending vertex of minimum label settles its exact shortest-path distance. -/
theorem DijkstraInv.exact_min {G : Graph} {s : Fin G.n} {closed : Set (Fin G.n)} {d : DistLabels G}
    (inv : DijkstraInv s closed d) {u : Fin G.n} (hu : Pending closed d u)
    (hmin : ∀ v, Pending closed d v → d u ≤ d v) :
    d u = G.dist s u := by
  apply le_antisymm _ (inv.upper u)
  by_cases hs : s ∈ closed
  · have hfin : G.dist s u ≠ ⊤ := ne_top_of_le_ne_top hu.2 (inv.upper u)
    obtain ⟨p, hp, hlen⟩ := Graph.exists_walk_eq_dist hfin
    obtain ⟨l, e, r, rfl, hl, hsrc, hdst⟩ := walk_exists_exit hp closed hs hu.1
    have hpre : d (G.src e) ≤ (G.len l : ℝ≥0∞) :=
      (inv.exactClosed _ hsrc).le.trans (Graph.dist_le_len hl)
    have hstep : d (G.dst e) ≤ (G.len (l ++ e :: r) : ℝ≥0∞) := by
      rw [Graph.len_append, Graph.len_cons, ENNReal.coe_add, ENNReal.coe_add, ← add_assoc]
      calc d (G.dst e) ≤ d (G.src e) + G.w e := inv.relaxed e hsrc
        _ ≤ (G.len l : ℝ≥0∞) + G.w e := add_le_add_left hpre _
        _ ≤ (G.len l : ℝ≥0∞) + G.w e + G.len r := le_self_add
    have hdstFin : d (G.dst e) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hstep
    exact (hmin _ ⟨hdst, hdstFin⟩).trans (hstep.trans_eq hlen)
  · have hle : d u ≤ d s := hmin s ⟨hs, by simp [inv.source]⟩
    simpa [inv.source] using hle.trans (show d s ≤ G.dist s u by simp [inv.source])

/-- When no pending vertices remain, the labels equal exact shortest-path distances everywhere. -/
theorem DijkstraInv.solves {G : Graph} {s : Fin G.n} {closed : Set (Fin G.n)} {d : DistLabels G}
    (inv : DijkstraInv s closed d) (hdone : ∀ v, ¬ Pending closed d v) :
    G.IsSSSP s d := by
  intro v
  refine le_antisymm (Graph.le_dist_of_relaxed inv.source ?_ v) (inv.upper v)
  intro e
  by_cases hc : G.src e ∈ closed
  · exact inv.relaxed e hc
  · have htop : d (G.src e) = ⊤ := by
      by_contra hne
      exact hdone _ ⟨hc, hne⟩
    simp [htop]

/-- Settling `u` and relaxing all outgoing edges of `u` preserves `DijkstraInv`. -/
theorem DijkstraInv.step {G : Graph} {s : Fin G.n} {closed : Set (Fin G.n)}
    {d d' : DistLabels G} {u : Fin G.n}
    (inv : DijkstraInv s closed d) (hu : d u = G.dist s u)
    (hdec : ∀ v, d' v ≤ d v) (hup : ∀ v, G.dist s v ≤ d' v)
    (hout : ∀ e, G.src e = u → d' (G.dst e) ≤ d' u + G.w e) :
    DijkstraInv s (insert u closed) d' := by
  have hfix (v : Fin G.n) (hv : d v = G.dist s v) : d' v = d v :=
    le_antisymm (hdec v) (hv.le.trans (hup v))
  refine ⟨?_, hup, ?_, ?_⟩
  · exact (le_antisymm (hdec s) (by rw [inv.source]; exact zero_le)).trans inv.source
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · exact (hfix v hu).trans hu
    · exact (hfix v (inv.exactClosed v hv')).trans (inv.exactClosed v hv')
  · intro e he
    rcases Set.mem_insert_iff.mp he with heq | he'
    · rw [heq]; exact hout e heq
    · rw [hfix (G.src e) (inv.exactClosed _ he')]
      exact (hdec (G.dst e)).trans (inv.relaxed e he')

/-- Any finite set of reachable vertices has cardinality at most `G.n` and at most `G.m + 1`. -/
theorem reachable_finset_card_le {G : Graph} {s : Fin G.n} (S : Finset (Fin G.n))
    (hreach : ∀ v ∈ S, G.Reachable s v) :
    S.card ≤ G.n ∧ S.card ≤ G.m + 1 := by
  classical
  refine ⟨?_, ?_⟩
  · simpa using S.card_le_univ
  · have hlast : ∀ v ∈ S.erase s, ∃ e : Fin G.m, G.dst e = v := by
      intro v hv
      have hne : v ≠ s := (Finset.mem_erase.mp hv).1
      obtain ⟨p, hp⟩ := hreach v (Finset.mem_erase.mp hv).2
      cases hrev : p.reverse with
      | nil =>
        have hp0 : p = [] := List.reverse_eq_nil_iff.mp hrev
        subst hp0
        exact (hne (Graph.isWalk_nil_iff.mp hp).symm).elim
      | cons e rest =>
        have hp' : p = rest.reverse ++ [e] := by
          have := congrArg List.reverse hrev
          simpa using this
        rw [hp'] at hp
        exact ⟨e, (Graph.IsWalk.concat_iff.mp hp).2⟩
    choose f hf using fun v : {x // x ∈ S.erase s} => hlast v.1 v.2
    have hinj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      rw [← hf a, ← hf b, hab]
    have hcard : (S.erase s).card ≤ G.m := by
      have hle := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_coe, Fintype.card_fin] at hle
      exact hle
    by_cases hs : s ∈ S
    · have := Finset.card_erase_add_one hs
      omega
    · have := Finset.erase_eq_of_notMem hs
      rw [this] at hcard
      omega

end HollowSSSP
