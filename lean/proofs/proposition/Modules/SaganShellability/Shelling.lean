import SaganShellability.Facets

namespace SaganSundaram

variable {α : Type*} [PartialOrder α] (r : RankedBounds α)

abbrev RankedBounds.Paths := { f : ℕ → α // r.Path f }

instance [Finite α] : Finite r.Paths :=
  Finite.of_injective (fun f : r.Paths => fun i : Fin (r.height + 1) => f.val i) (by
    intro f g eq
    apply Subtype.ext
    funext i
    by_cases hi : i ≤ r.height
    · exact congrFun eq ⟨i, Nat.lt_succ_of_le hi⟩
    · exact (f.property.last i (by omega)).trans (g.property.last i (by omega)).symm)

def RankedBounds.ChainBefore (key : α → ℕ) (bound : ℕ) (a b : r.Paths) : Prop :=
  ∃ i, FirstDifference r.height (AtomEarlier (· ⋖ ·) key bound) a.val b.val i

theorem RankedBounds.chainBefore_irrefl (key : α → ℕ) (bound : ℕ) (a : r.Paths) :
    ¬ r.ChainBefore key bound a a := by
  rintro ⟨i, _, _, _, hne, _⟩
  exact hne rfl

theorem RankedBounds.chainBefore_trans {key : α → ℕ} {bound : ℕ} {a b c : r.Paths}
    (hab : r.ChainBefore key bound a b) (hbc : r.ChainBefore key bound b c) :
    r.ChainBefore key bound a c := by
  obtain ⟨i, hip, hie, hiBefore, hiNe, hiLt⟩ := hab
  obtain ⟨j, hjp, hje, hjBefore, hjNe, hjLt⟩ := hbc
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · have hiEq := hjBefore i hij
    have hScore := score_prefix (· ⋖ ·) key bound (a := b.val) (b := c.val) i
      (fun k hk => hjBefore k (hk.trans hij))
    exact ⟨i, hip, hie, (fun k hk => (hiBefore k hk).trans (hjBefore k (hk.trans hij))),
      (hiEq ▸ hiNe), (by simpa only [AtomEarlier, hScore, hiEq] using hiLt)⟩
  · have hScore := score_prefix (· ⋖ ·) key bound (a := b.val) (b := c.val) i hjBefore
    have hiLt' : AtomEarlier (· ⋖ ·) key bound c.val i (a.val i) (b.val i) := by
      simpa only [AtomEarlier, hScore] using hiLt
    have hLt : AtomEarlier (· ⋖ ·) key bound c.val i (a.val i) (c.val i) := Nat.lt_trans hiLt' hjLt
    exact ⟨i, hip, hie, fun k hk => (hiBefore k hk).trans (hjBefore k hk),
      fun he => (Nat.lt_irrefl _) (he ▸ hLt), hLt⟩
  · have hjEq := hiBefore j hji
    exact ⟨j, hjp, hje, (fun k hk => (hiBefore k (hk.trans hji)).trans (hjBefore k hk)),
      (by simpa only [hjEq] using hjNe), (by simpa only [hjEq] using hjLt)⟩

theorem RankedBounds.chainBefore_total {key : α → ℕ} {bound : ℕ}
    (hk : Function.Injective key) (hBound : ∀ x, key x < bound) {a b : r.Paths} (hne : a ≠ b) :
    r.ChainBefore key bound a b ∨ r.ChainBefore key bound b a := by
  classical
  have hd : ∃ i, a.val i ≠ b.val i := by
    by_contra! h
    exact hne (Subtype.ext (funext h))
  let i := Nat.find hd
  have hNe : a.val i ≠ b.val i := Nat.find_spec hd
  have hPrefix : ∀ k < i, a.val k = b.val k := fun k hk => not_not.mp (Nat.find_min hd hk)
  have hiPos : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, a.property.first, b.property.first] at hNe
    exact hNe rfl
  have hiEnd : i < r.height := by
    by_contra! h
    exact hNe ((a.property.last _ h).trans (b.property.last _ h).symm)
  have hScores := score_prefix (· ⋖ ·) key bound (a := a.val) (b := b.val) i hPrefix
  have hInj := score_injective (· ⋖ ·) hk hBound b.val i
  have hScoreNe := hInj.ne hNe
  rcases lt_or_gt_of_ne hScoreNe with hlt | hgt
  · exact Or.inl ⟨i, hiPos, hiEnd, hPrefix, hNe, hlt⟩
  · exact Or.inr ⟨i, hiPos, hiEnd, fun k hk => (hPrefix k hk).symm, hNe.symm,
      by simpa only [AtomEarlier, hScores] using hgt⟩

def RankedBounds.Shellable [DecidableEq α] : Prop :=
  ∃ facets : List (Finset α), facets.Nodup ∧ (∀ f, f ∈ facets ↔ r.IsFacet f) ∧
    ∀ i j : Fin facets.length, i < j → ∃ k : Fin facets.length, k < j ∧
      ∃ x : α, x ∉ facets.get i ∧ facets.get j \ facets.get k = {x}

theorem RankedBounds.interior_diff_singleton [DecidableEq α] {a b c : r.Paths} {i : ℕ}
    (hi : 0 < i) (hiEnd : i < r.height) (hneA : a.val i ≠ b.val i) (hneC : c.val i ≠ b.val i)
    (hc : ∀ j, j ≠ i → c.val j = b.val j) :
    b.val i ∉ r.interior a.val ∧ r.interior b.val \ r.interior c.val = {b.val i} := by
  refine ⟨?_, ?_⟩
  · intro ha
    apply hneA
    simpa only [b.property.rank_eq hiEnd.le] using (a.property.node_of_mem ha).2.2
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hcOut⟩
      obtain ⟨j, hj, hjEnd, rfl⟩ := r.mem_interior.mp hb
      have heq : j = i := by
        by_contra hne
        exact hcOut (r.mem_interior.mpr ⟨j, hj, hjEnd, hc j hne⟩)
      rw [heq]
    · rintro rfl
      refine ⟨r.mem_interior.mpr ⟨i, hi, hiEnd, rfl⟩, ?_⟩
      intro hIn
      apply hneC
      simpa only [b.property.rank_eq hiEnd.le] using (c.property.node_of_mem hIn).2.2

theorem RankedBounds.shellable_of_common_covers [DecidableEq α] [Finite α] {key : α → ℕ}
    {bound : ℕ} (hKey : Function.Injective key) (hBound : ∀ x, key x < bound)
    (hCommon : ∀ {a b : r.Paths} {i t : ℕ},
      FirstDifference r.height (AtomEarlier (· ⋖ ·) key bound) a.val b.val i →
      i < t → t ≤ r.height → a.val t = b.val t →
      ∃ z, Preferred (· ⋖ ·) (AtomEarlier (· ⋖ ·) key bound) b.val i z ∧
        b.val i ⋖ z ∧ z ≤ b.val t) : r.Shellable := by
  classical
  let rel (a b : r.Paths) := a = b ∨ r.ChainBefore key bound a b
  let : IsTrans r.Paths rel := ⟨fun a b c hab hbc => by
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    exact Or.inr (r.chainBefore_trans hab hbc)⟩
  let : Std.Antisymm rel := ⟨fun a b hab hba => by
    rcases hab with he | hab
    · exact he
    rcases hba with he | hba
    · exact he.symm
    exact (r.chainBefore_irrefl key bound a (r.chainBefore_trans hab hba)).elim⟩
  let : Std.Total rel := ⟨fun a b => by
    by_cases he : a = b
    · exact Or.inl (Or.inl he)
    exact (r.chainBefore_total hKey hBound he).imp Or.inr Or.inr⟩
  let := Fintype.ofFinite r.Paths
  let paths := (Finset.univ : Finset r.Paths).sort rel
  let face (a : r.Paths) := r.interior a.val
  have hInj : Function.Injective face := fun a b he => Subtype.ext (a.property.ext_nodes b.property he)
  have hPathsNodup : paths.Nodup := Finset.sort_nodup _ _
  have hEvery (a : r.Paths) : a ∈ paths := (Finset.mem_sort _).mpr (Finset.mem_univ _)
  have hBefore {i j : Fin paths.length} (h : i < j) : r.ChainBefore key bound (paths.get i) (paths.get j) := by
    have hp : paths.Pairwise rel := Finset.pairwise_sort _ _
    rcases hp.rel_get_of_lt h with he | hlt
    · exact ((ne_of_lt h) (hPathsNodup.get_inj_iff.mp he)).elim
    · exact hlt
  let facets := paths.map face
  refine ⟨facets, hPathsNodup.map hInj, ?_, ?_⟩
  · intro s
    change s ∈ paths.map face ↔ r.IsFacet s
    constructor
    · rintro h
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      exact a.property.interior_facet
    · intro hs
      obtain ⟨f, hf, hEq⟩ := r.facet_eq_interior hs
      exact List.mem_map.mpr ⟨⟨f, hf⟩, hEvery _, hEq⟩
  · intro i j hij
    have hLengths : facets.length = paths.length := List.length_map face
    let i' : Fin paths.length := Fin.cast hLengths i
    let j' : Fin paths.length := Fin.cast hLengths j
    have hij' : i' < j' := hij
    let a := paths.get i'
    let b := paths.get j'
    have hab := hBefore hij'
    obtain ⟨c, hc, k, hFirst, hAne, hAgree⟩ :=
      ridge_of_recursive_order (fun ha hb => (ha.last _ le_rfl).trans (hb.last _ le_rfl).symm)
        (fun _ hp _ => atom_earlier_of_preferred hBound hp)
        (fun ha hb => hCommon (a := ⟨_, ha⟩) (b := ⟨_, hb⟩))
        (fun hb => hb.replace) (fun hb => hb.splice) a.property b.property hab
    let c' : r.Paths := ⟨c, hc⟩
    obtain ⟨k', hk⟩ := List.mem_iff_get.mp (hEvery c')
    have hcb : r.ChainBefore key bound (paths.get k') b := hk.symm ▸ ⟨k, hFirst⟩
    have hkj : k' < j' := by
      by_contra! h
      rcases eq_or_lt_of_le h with he | hlt
      · rw [← he] at hcb
        exact r.chainBefore_irrefl key bound b hcb
      · exact r.chainBefore_irrefl key bound b (r.chainBefore_trans (hBefore hlt) hcb)
    have hRidge := r.interior_diff_singleton (a := a) (b := b) (c := c')
      hFirst.1 hFirst.2.1 hAne hFirst.2.2.2.1 hAgree
    refine ⟨Fin.cast hLengths.symm k', hkj, b.val k, ?_, ?_⟩
    · change b.val k ∉ (paths.map face)[i.val]
      rw [List.getElem_map]
      exact hRidge.1
    · change (paths.map face)[j.val] \ (paths.map face)[k'.val] = {b.val k}
      rw [List.getElem_map, List.getElem_map]
      change r.interior b.val \ r.interior (paths.get k').val = {b.val k}
      rw [hk]
      exact hRidge.2

end SaganSundaram
