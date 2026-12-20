import Submission.Tree

/-!
Hollowing tree surgery for `decreaseKey` (both `rank < 3` and `3 ≤ rank`) and
forest-level potential / node-count helpers.
-/

namespace HollowSSSP

open Frontier Frontier.RAM
open scoped NNReal

namespace HTree

/-- Hollowing a full node `u` of rank `< 3` inside a valid tree `t` preserves `Valid`
    and increases `hollowDeg` by at most `2`. -/
theorem Valid.hollow_lt_three {st : Memory} {isR : Bool} {t : HTree} {u : ℕ}
    (hv : Valid st isR t) (hnd : t.nodes.Nodup) (hu : u ∈ t.nodes)
    (hfull : st.wa "item" u ≠ st.w "NONE") (hrk : st.wa "rank" u < 3) :
    Valid (st.storeW "item" u (st.w "NONE")) isR t ∧
    hollowDeg (st.storeW "item" u (st.w "NONE")) t ≤ hollowDeg st t + 2 := by
  match t with
  | .node id cs =>
    simp only [Valid] at hv
    rcases hv with ⟨hid, hrflag, hcl, hk, hrank, hcs⟩
    have hnd' : id ∉ cs.flatMap nodes ∧ (cs.flatMap nodes).Nodup := by
      simpa [nodes, List.nodup_cons] using hnd
    have hnot_id : ∀ c ∈ cs, ∀ x ∈ c.nodes, x ≠ id := by
      intro c hc x hx heq; rw [heq] at hx
      exact hnd'.1 (List.mem_flatMap.mpr ⟨c, hc, hx⟩)
    let st' := st.storeW "item" u (st.w "NONE")
    change Valid st' isR (node id cs) ∧ hollowDeg st' (node id cs) ≤ hollowDeg st (node id cs) + 2
    by_cases hid_u : id = u
    · subst hid_u
      have hlen : cs.length = st.wa "rank" id := by
        split_ifs at hrank
        have := congrArg List.length hrank
        simpa using this
      have hcs' : ∀ c ∈ cs, Valid st' false c := fun c hc =>
        (hcs c hc).congr ((List.nodup_flatMap.mp hnd'.2).1 c hc) rfl le_rfl
          (fun _ _ => rfl)
          (fun x hx => by simp [st', State.storeW, hnot_id c hc x hx])
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      have hdeg_cs : cs.map (hollowDeg st') = cs.map (hollowDeg st) :=
        List.map_congr_left fun c hc => hollowDeg_congr rfl fun x hx => by
          simp [st', State.storeW, hnot_id c hc x hx]
      refine ⟨?_, ?_⟩
      · simp only [Valid]
        refine ⟨hid, hrflag, hcl.congr rfl le_rfl (fun _ _ => rfl), hk, ?_, hcs'⟩
        have hhol : st'.wa "item" id = st'.w "NONE" := by simp [st', State.storeW]
        split_ifs at hrank ⊢
        · contradiction
        · exact Or.inl hrank
      · simp only [hollowDeg, hdeg_cs]
        have hhol : st'.wa "item" id = st'.w "NONE" := by simp [st', State.storeW]
        split_ifs <;> omega
    · have hu_cs : ∃ c ∈ cs, u ∈ c.nodes := by
        simp only [nodes, List.mem_cons, List.mem_flatMap] at hu
        exact hu.resolve_left (Ne.symm hid_u)
      obtain ⟨c0, hc0, huc0⟩ := hu_cs
      have hc0_lt_sz : c0.size < (HTree.node id cs).size := by
        have hle : c0.size ≤ (cs.map size).sum := List.le_sum_of_mem (List.mem_map_of_mem hc0)
        simp only [size]; omega
      have hc0_nd : c0.nodes.Nodup := (List.nodup_flatMap.mp hnd'.2).1 c0 hc0
      have hih := (hcs c0 hc0).hollow_lt_three hc0_nd huc0 hfull hrk
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hc0
      have hflat : ((pre ++ c0 :: post).flatMap nodes).Nodup := hnd'.2
      have hmem_in : ∀ d ∈ pre ++ post, d ∈ pre ++ c0 :: post := fun d hd => by
        simp only [List.mem_append, List.mem_cons] at hd ⊢; tauto
      have hdisj_other : ∀ d ∈ pre ++ post, ∀ x ∈ d.nodes, x ≠ u := by
        intro d hd x hx heq; rw [heq] at hx
        have hsplit : (pre ++ c0 :: post).flatMap nodes =
            pre.flatMap nodes ++ (c0.nodes ++ post.flatMap nodes) := by simp [List.flatMap_append]
        rw [hsplit] at hflat
        rcases List.mem_append.mp hd with hpre | hpost
        · exact (List.nodup_append.mp hflat).2.2 u (List.mem_flatMap.mpr ⟨d, hpre, hx⟩) u (List.mem_append_left _ huc0) rfl
        · exact (List.nodup_append.mp (List.nodup_append.mp hflat).2.1).2.2 u huc0 u (List.mem_flatMap.mpr ⟨d, hpost, hx⟩) rfl
      have hother_v : ∀ d ∈ pre ++ post, Valid st' false d := fun d hd =>
        (hcs d (hmem_in d hd)).congr ((List.nodup_flatMap.mp hflat).1 d (hmem_in d hd))
          rfl le_rfl (fun _ _ => rfl)
          (fun x hx => by simp [st', State.storeW, hdisj_other d hd x hx])
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      have hother_deg : ∀ d ∈ pre ++ post, hollowDeg st' d = hollowDeg st d := fun d hd =>
        hollowDeg_congr rfl fun x hx => by simp [st', State.storeW, hdisj_other d hd x hx]
      refine ⟨?_, ?_⟩
      · simp only [Valid]
        refine ⟨hid, hrflag, hcl.congr rfl le_rfl (fun _ _ => rfl), hk, ?_, ?_⟩
        · have hid_item : st'.wa "item" id = st.wa "item" id := by simp [st', State.storeW, hid_u]
          have hnone_eq : st'.w "NONE" = st.w "NONE" := rfl
          have hrk_eq : st'.wa "rank" id = st.wa "rank" id := rfl
          have hmap_eq : (pre ++ c0 :: post).map (fun c => st'.wa "rank" c.root) =
              (pre ++ c0 :: post).map (fun c => st.wa "rank" c.root) := rfl
          rw [hid_item, hnone_eq, hrk_eq, hmap_eq]; exact hrank
        · intro d hd
          simp only [List.mem_append, List.mem_cons] at hd
          rcases hd with h1 | rfl | h2
          · exact hother_v d (List.mem_append_left _ h1)
          · exact hih.1
          · exact hother_v d (List.mem_append_right _ h2)
      · have hid_item : st'.wa "item" id = st.wa "item" id := by simp [st', State.storeW, hid_u]
        have hpre_eq : pre.map (hollowDeg st') = pre.map (hollowDeg st) :=
          List.map_congr_left fun d hd => hother_deg d (List.mem_append_left _ hd)
        have hpost_eq : post.map (hollowDeg st') = post.map (hollowDeg st) :=
          List.map_congr_left fun d hd => hother_deg d (List.mem_append_right _ hd)
        simp only [hollowDeg, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          hid_item, hpre_eq, hpost_eq]
        have hle : hollowDeg st' c0 ≤ hollowDeg st c0 + 2 := hih.2
        have hnone_eq : st'.w "NONE" = st.w "NONE" := rfl
        rw [hnone_eq]; omega
termination_by t.size
decreasing_by exact hc0_lt_sz

/-- Hollowing a full node `u` of rank `≥ 3` inside a valid tree `t` splits off the tail
    of `u`'s children past its first two children `c1, c2`, preserving `Valid` on both the
    modified tree `t'` and every extracted tail child, keeping `t'.root = t.root`, permuting
    `t.nodes`, and increasing total `hollowDeg` by exactly `2`. -/
theorem Valid.hollow_ge_three {st : Memory} {isR : Bool} {t : HTree} {u : ℕ}
    (hv : Valid st isR t) (hnd : t.nodes.Nodup) (hu : u ∈ t.nodes)
    (hfull : st.wa "item" u ≠ st.w "NONE") (hrk : 3 ≤ st.wa "rank" u) :
    ∃ (c1 c2 : HTree) (tail : List HTree) (t' : HTree),
      c1.root = st.wa "child" u ∧
      c1.root < st.w "nextFree" ∧
      c2.root = st.wa "next" c1.root ∧
      c2.root < st.w "nextFree" ∧
      c2.root ∈ t'.nodes ∧
      c2.root ≠ t.root ∧
      c2.root ∉ tail.flatMap nodes ∧
      ChildListRep st (st.wa "next" c2.root) (tail.map HTree.root) ∧
      (∀ c ∈ tail, st.va "key" u ≤ st.va "key" c.root) ∧
      tail.map (fun c => st.wa "rank" c.root) = (List.range (st.wa "rank" u - 2)).reverse ∧
      t'.root = t.root ∧
      (t'.nodes ++ tail.flatMap nodes).Perm t.nodes ∧
      Valid ((st.storeW "item" u (st.w "NONE")).storeW "next" c2.root (st.w "NONE")) isR t' ∧
      (∀ c ∈ tail, Valid ((st.storeW "item" u (st.w "NONE")).storeW "next" c2.root (st.w "NONE")) false c) ∧
      hollowDeg ((st.storeW "item" u (st.w "NONE")).storeW "next" c2.root (st.w "NONE")) t' +
        (tail.map (hollowDeg ((st.storeW "item" u (st.w "NONE")).storeW "next" c2.root (st.w "NONE")))).sum =
        hollowDeg st t + 2 := by
  match t with
  | .node id cs =>
    have hnd' : id ∉ cs.flatMap nodes ∧ (cs.flatMap nodes).Nodup := by
      simpa [nodes, List.nodup_cons] using hnd
    by_cases hid_u : id = u
    · subst hid_u
      obtain ⟨c1, c2, tail, rfl, hr1, hr2, htail_rk⟩ := hv.split_full_ge_three hfull hrk
      simp only [Valid] at hv
      rcases hv with ⟨hid, hrflag, hcl, hk, _, hcs⟩
      simp only [List.map_cons, ChildListRep] at hcl
      rcases hcl with ⟨hc1_eq, hc1_lt, hc2_eq, hc2_lt, htail_cl⟩
      have hflat : (c1.nodes ++ (c2.nodes ++ tail.flatMap nodes)).Nodup := by
        simpa [List.flatMap_cons] using hnd'.2
      have hnd_c1 : c1.nodes.Nodup := (List.nodup_append.mp hflat).1
      have hnd_c2_tail : (c2.nodes ++ tail.flatMap nodes).Nodup := (List.nodup_append.mp hflat).2.1
      have hnd_c2 : c2.nodes.Nodup := (List.nodup_append.mp hnd_c2_tail).1
      have hnd_tail : (tail.flatMap nodes).Nodup := (List.nodup_append.mp hnd_c2_tail).2.1
      have hc2_not_c1 : ∀ x ∈ c1.nodes, x ≠ c2.root := by
        intro x hx heq; rw [heq] at hx
        exact (List.nodup_append.mp hflat).2.2 c2.root hx c2.root (List.mem_append_left _ c2.root_mem_nodes) rfl
      have hc2_not_tail : c2.root ∉ tail.flatMap nodes := fun hmem =>
        (List.nodup_append.mp hnd_c2_tail).2.2 c2.root c2.root_mem_nodes c2.root hmem rfl
      have hu_not_cs : ∀ c ∈ c1 :: c2 :: tail, ∀ x ∈ c.nodes, x ≠ id := by
        intro c hc x hx heq; rw [heq] at hx
        exact hnd'.1 (List.mem_flatMap.mpr ⟨c, hc, hx⟩)
      let t' : HTree := .node id [c1, c2]
      let st' := (st.storeW "item" id (st.w "NONE")).storeW "next" c2.root (st.w "NONE")
      refine ⟨c1, c2, tail, t', hc1_eq.symm, hc1_lt, hc2_eq.symm, hc2_lt, ?_,
        hu_not_cs c2 (by simp) c2.root c2.root_mem_nodes, hc2_not_tail,
        htail_cl, fun c hc => hk c (by simp [hc]), htail_rk, rfl, ?_, ?_, ?_, ?_⟩
      · simp only [t', nodes, List.mem_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append]
        exact Or.inr (Or.inr c2.root_mem_nodes)
      · have heq : t'.nodes ++ tail.flatMap nodes = (HTree.node id (c1 :: c2 :: tail)).nodes := by
          simp [t', nodes, List.flatMap_cons, List.append_assoc]
        rw [heq]
      · change Valid st' isR t'
        simp only [t', Valid]
        refine ⟨hid, hrflag, ?_, fun c hc => hk c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> simp), ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, ChildListRep]
          refine ⟨hc1_eq, hc1_lt, ?_, hc2_lt, by simp [st', State.storeW]⟩
          have hc1_ne_c2 : c1.root ≠ c2.root := hc2_not_c1 c1.root c1.root_mem_nodes
          simpa [st', State.storeW, hc1_ne_c2] using hc2_eq
        · have hhol : st'.wa "item" id = st'.w "NONE" := by simp [st', State.storeW]
          split_ifs
          · contradiction
          · exact Or.inr ⟨hrk, by simp [st', State.storeW, hr1, hr2]⟩
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with hc_eq | hc_eq
          · rw [hc_eq]
            exact (hcs c1 (by simp)).congr hnd_c1 rfl le_rfl (fun _ _ => rfl)
              (fun x hx => by simp [st', State.storeW, hu_not_cs c1 (by simp) x hx])
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun x hx _ => by simp [st', State.storeW, hc2_not_c1 x hx])
          · rw [hc_eq]
            exact (hcs c2 (by simp)).congr hnd_c2 rfl le_rfl (fun _ _ => rfl)
              (fun x hx => by simp [st', State.storeW, hu_not_cs c2 (by simp) x hx])
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun x _ hne => by simp [st', State.storeW, hne])
      · intro c hc
        exact (hcs c (by simp [hc])).congr ((List.nodup_flatMap.mp hnd_tail).1 c hc) rfl le_rfl
          (fun _ _ => rfl)
          (fun x hx => by simp [st', State.storeW, hu_not_cs c (by simp [hc]) x hx])
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun x hx _ => by
            have hne : x ≠ c2.root := fun h => hc2_not_tail (h ▸ List.mem_flatMap.mpr ⟨c, hc, hx⟩)
            simp [st', State.storeW, hne])
      · change hollowDeg st' t' + (tail.map (hollowDeg st')).sum = hollowDeg st (node id (c1 :: c2 :: tail)) + 2
        have hhol : st'.wa "item" id = st'.w "NONE" := by simp [st', State.storeW]
        have hd1 : hollowDeg st' c1 = hollowDeg st c1 := hollowDeg_congr rfl fun x hx => by
          simp [st', State.storeW, hu_not_cs c1 (by simp) x hx]
        have hd2 : hollowDeg st' c2 = hollowDeg st c2 := hollowDeg_congr rfl fun x hx => by
          simp [st', State.storeW, hu_not_cs c2 (by simp) x hx]
        have hdt : tail.map (hollowDeg st') = tail.map (hollowDeg st) :=
          List.map_congr_left fun c hc => hollowDeg_congr rfl fun x hx => by
            simp [st', State.storeW, hu_not_cs c (by simp [hc]) x hx]
        simp only [t', hollowDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.length_cons, List.length_nil, hd1, hd2, hdt]
        split_ifs <;> omega
    · simp only [Valid] at hv
      rcases hv with ⟨hid, hrflag, hcl, hk, hrank, hcs⟩
      have hu_cs : ∃ c ∈ cs, u ∈ c.nodes := by
        simp only [nodes, List.mem_cons, List.mem_flatMap] at hu
        exact hu.resolve_left (Ne.symm hid_u)
      obtain ⟨c0, hc0, huc0⟩ := hu_cs
      have hc0_lt_sz : c0.size < (HTree.node id cs).size := by
        have hle : c0.size ≤ (cs.map size).sum := List.le_sum_of_mem (List.mem_map_of_mem hc0)
        simp only [size]; omega
      have hc0_nd : c0.nodes.Nodup := (List.nodup_flatMap.mp hnd'.2).1 c0 hc0
      obtain ⟨c1, c2, tail, c0', hc1_eq, hc1_lt, hc2_eq, hc2_lt, hc2_in_c0', hc2_ne_c0, hc2_not_tail,
        htail_cl, htail_k, htail_rk, hc0'_root, hperm_c0, hc0'_valid, htail_valid, hdeg_c0⟩ :=
        (hcs c0 hc0).hollow_ge_three hc0_nd huc0 hfull hrk
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hc0
      have hflat : ((pre ++ c0 :: post).flatMap nodes).Nodup := hnd'.2
      have hmem_in : ∀ d ∈ pre ++ post, d ∈ pre ++ c0 :: post := fun d hd => by
        simp only [List.mem_append, List.mem_cons] at hd ⊢; tauto
      have hc2_in_c0 : c2.root ∈ c0.nodes :=
        hperm_c0.subset (List.mem_append_left _ hc2_in_c0')
      have hsplit : (pre ++ c0 :: post).flatMap nodes =
          pre.flatMap nodes ++ (c0.nodes ++ post.flatMap nodes) := by simp [List.flatMap_append]
      have hdisj_c0 : ∀ d ∈ pre ++ post, ∀ x ∈ d.nodes, x ∉ c0.nodes := by
        intro d hd x hx hxc0
        rw [hsplit] at hflat
        rcases List.mem_append.mp hd with hpre | hpost
        · exact (List.nodup_append.mp hflat).2.2 x (List.mem_flatMap.mpr ⟨d, hpre, hx⟩) x (List.mem_append_left _ hxc0) rfl
        · exact (List.nodup_append.mp (List.nodup_append.mp hflat).2.1).2.2 x hxc0 x (List.mem_flatMap.mpr ⟨d, hpost, hx⟩) rfl
      have hc2_ne_id : c2.root ≠ id := fun h =>
        hnd'.1 (List.mem_flatMap.mpr ⟨c0, by simp, h ▸ hc2_in_c0⟩)
      let t' : HTree := .node id (pre ++ c0' :: post)
      let st' := (st.storeW "item" u (st.w "NONE")).storeW "next" c2.root (st.w "NONE")
      have hother_v : ∀ d ∈ pre ++ post, Valid st' false d := fun d hd =>
        (hcs d (hmem_in d hd)).congr ((List.nodup_flatMap.mp hflat).1 d (hmem_in d hd))
          rfl le_rfl (fun _ _ => rfl)
          (fun x hx => by
            have hne : x ≠ u := fun h => hdisj_c0 d hd x hx (h ▸ huc0)
            simp [st', State.storeW, hne])
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun x hx _ => by
            have hne : x ≠ c2.root := fun h => hdisj_c0 d hd x hx (h ▸ hc2_in_c0)
            simp [st', State.storeW, hne])
      have hother_deg : ∀ d ∈ pre ++ post, hollowDeg st' d = hollowDeg st d := fun d hd =>
        hollowDeg_congr rfl fun x hx => by
          have hne : x ≠ u := fun h => hdisj_c0 d hd x hx (h ▸ huc0)
          simp [st', State.storeW, hne]
      refine ⟨c1, c2, tail, t', hc1_eq, hc1_lt, hc2_eq, hc2_lt, ?_, hc2_ne_id, hc2_not_tail,
        htail_cl, htail_k, htail_rk, rfl, ?_, ?_, htail_valid, ?_⟩
      · simp only [t', nodes, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨c0', by simp, hc2_in_c0'⟩
      · simp only [t', nodes, List.flatMap_append, List.flatMap_cons]
        have h1 : (id :: (pre.flatMap nodes ++ (c0'.nodes ++ post.flatMap nodes))) ++ tail.flatMap nodes =
            id :: (pre.flatMap nodes ++ (c0'.nodes ++ (post.flatMap nodes ++ tail.flatMap nodes))) := by
          simp [List.append_assoc]
        have h2 : List.Perm
            (id :: (pre.flatMap nodes ++ (c0'.nodes ++ (post.flatMap nodes ++ tail.flatMap nodes))))
            (id :: (pre.flatMap nodes ++ (c0'.nodes ++ (tail.flatMap nodes ++ post.flatMap nodes)))) :=
          List.Perm.cons id (List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm))
        have h3 : id :: (pre.flatMap nodes ++ (c0'.nodes ++ (tail.flatMap nodes ++ post.flatMap nodes))) =
            id :: (pre.flatMap nodes ++ ((c0'.nodes ++ tail.flatMap nodes) ++ post.flatMap nodes)) := by
          simp [List.append_assoc]
        have h4 : List.Perm
            (id :: (pre.flatMap nodes ++ ((c0'.nodes ++ tail.flatMap nodes) ++ post.flatMap nodes)))
            (id :: (pre.flatMap nodes ++ (c0.nodes ++ post.flatMap nodes))) :=
          List.Perm.cons id (List.Perm.append_left _ (List.Perm.append_right _ hperm_c0))
        rw [h1]
        exact h2.trans (h3 ▸ h4)
      · change Valid st' isR t'
        simp only [t', Valid]
        have hmap_root : (pre ++ c0' :: post).map HTree.root = (pre ++ c0 :: post).map HTree.root := by
          simp [hc0'_root]
        have hmap_rank : (pre ++ c0' :: post).map (fun c => st'.wa "rank" c.root) =
            (pre ++ c0 :: post).map (fun c => st.wa "rank" c.root) := by
          simp [st', State.storeW, hc0'_root]
        refine ⟨hid, hrflag, ?_, ?_, ?_, ?_⟩
        · rw [hmap_root]
          refine hcl.congr rfl le_rfl ?_
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨d, hd, rfl⟩ := hx
          have hne : d.root ≠ c2.root := by
            simp only [List.mem_append, List.mem_cons] at hd
            rcases hd with h1 | rfl | h2
            · exact fun h => hdisj_c0 d (List.mem_append_left _ h1) d.root d.root_mem_nodes (h ▸ hc2_in_c0)
            · exact Ne.symm hc2_ne_c0
            · exact fun h => hdisj_c0 d (List.mem_append_right _ h2) d.root d.root_mem_nodes (h ▸ hc2_in_c0)
          simp [st', State.storeW, hne]
        · intro d hd
          simp only [List.mem_append, List.mem_cons] at hd
          rcases hd with h1 | rfl | h2
          · exact hk d (by simp [h1])
          · rw [hc0'_root]; exact hk c0 (by simp)
          · exact hk d (by simp [h2])
        · have hid_item : st'.wa "item" id = st.wa "item" id := by simp [st', State.storeW, hid_u]
          have hnone_eq : st'.w "NONE" = st.w "NONE" := rfl
          have hrk_eq : st'.wa "rank" id = st.wa "rank" id := rfl
          rw [hid_item, hnone_eq, hrk_eq, hmap_rank]; exact hrank
        · intro d hd
          simp only [List.mem_append, List.mem_cons] at hd
          rcases hd with h1 | rfl | h2
          · exact hother_v d (List.mem_append_left _ h1)
          · exact hc0'_valid
          · exact hother_v d (List.mem_append_right _ h2)
      · change hollowDeg st' t' + (tail.map (hollowDeg st')).sum = hollowDeg st (node id (pre ++ c0 :: post)) + 2
        have hid_item : st'.wa "item" id = st.wa "item" id := by simp [st', State.storeW, hid_u]
        have hnone_eq : st'.w "NONE" = st.w "NONE" := rfl
        have hlen_eq : (pre ++ c0' :: post).length = (pre ++ c0 :: post).length := by simp
        have hpre_eq : pre.map (hollowDeg st') = pre.map (hollowDeg st) :=
          List.map_congr_left fun d hd => hother_deg d (List.mem_append_left _ hd)
        have hpost_eq : post.map (hollowDeg st') = post.map (hollowDeg st) :=
          List.map_congr_left fun d hd => hother_deg d (List.mem_append_right _ hd)
        simp only [t', hollowDeg, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          hid_item, hnone_eq, hlen_eq, hpre_eq, hpost_eq]
        have hdeg_c0' : hollowDeg st' c0' + (tail.map (hollowDeg st')).sum = hollowDeg st c0 + 2 := hdeg_c0
        omega
termination_by t.size
decreasing_by exact hc0_lt_sz

end HTree

end HollowSSSP
