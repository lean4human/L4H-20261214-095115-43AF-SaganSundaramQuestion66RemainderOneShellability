import SaganShellability.PartitionPrefix

namespace SaganSundaram

structure CutSelection {d n : ℕ} (p : Partition d n) where
  count : ℕ
  cut : ℕ → ℕ
  first : cut 0 = 0
  last : cut count = p.val.length
  increasing : ∀ i j, i < j → j ≤ count → cut i < cut j
  gap : ∀ i < count, cut (i + 1) - cut i ≡ 1 [MOD d]

theorem CutSelection.cut_le {d n : ℕ} {p : Partition d n} (s : CutSelection p)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.count) : s.cut i ≤ s.cut j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (s.increasing i j hlt hj).le

theorem CutSelection.cut_lt_iff {d n : ℕ} {p : Partition d n} (s : CutSelection p)
    {i j : ℕ} (hi : i ≤ s.count) (hj : j ≤ s.count) : s.cut i < s.cut j ↔ i < j :=
  ⟨fun h => lt_of_not_ge fun hji => (not_lt_of_ge (s.cut_le hji hi)) h,
    fun h => s.increasing i j h hj⟩

theorem CutSelection.locate {d n : ℕ} {p : Partition d n} (s : CutSelection p)
    {j : ℕ} (h : j < p.val.length) : ∃ i < s.count, s.cut i ≤ j ∧ j < s.cut (i + 1) := by
  classical
  have hex : ∃ k, j < s.cut k := ⟨s.count, s.last ▸ h⟩
  let k := Nat.find hex
  have hk : j < s.cut k := Nat.find_spec hex
  have hkBound : k ≤ s.count := Nat.find_min' hex (s.last ▸ h)
  have hkPos : 0 < k := by
    by_contra! hkZero
    rw [Nat.eq_zero_of_le_zero hkZero, s.first] at hk
    omega
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · exact Nat.le_of_not_gt (Nat.find_min hex (by omega : k - 1 < Nat.find hex))
  · simpa only [show k - 1 + 1 = k by omega] using hk

def CutSelection.blocks {d n : ℕ} {p : Partition d n} (s : CutSelection p) : List (Finset (Fin n)) :=
  List.ofFn fun i : Fin s.count => blockSpan p (s.cut i) (s.cut (i.val + 1))

@[simp] theorem CutSelection.length_blocks {d n : ℕ} {p : Partition d n} (s : CutSelection p) :
    s.blocks.length = s.count := List.length_ofFn

theorem CutSelection.get_block {d n : ℕ} {p : Partition d n} (s : CutSelection p)
    (i : Fin s.blocks.length) : s.blocks.get i = blockSpan p (s.cut i) (s.cut (i.val + 1)) := by
  change (List.ofFn fun j : Fin s.count => blockSpan p (s.cut j) (s.cut (j.val + 1)))[i.val] = _
  rw [List.getElem_ofFn]

def CutSelection.coarsen {d n : ℕ} {p : Partition d n} (s : CutSelection p) : Partition d n := by
  refine ⟨s.blocks, ?_, ?_⟩
  · intro block hBlock
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hBlock
    rw [s.get_block]
    have hi : i.val + 1 ≤ s.count := by simpa using i.isLt
    have hBound : s.cut (i.val + 1) ≤ p.val.length := s.last ▸ s.cut_le hi le_rfl
    exact ⟨blockSpan_nonempty p (s.increasing i (i.val + 1) (Nat.lt_succ_self _) hi) hBound,
      (blockSpan_card_congruent p hBound).trans (s.gap i (by simpa using i.isLt))⟩
  · intro x
    obtain ⟨j, hx, _⟩ := p.property.2 x
    obtain ⟨i, hi, ha, hb⟩ := s.locate j.isLt
    let i' : Fin s.blocks.length := ⟨i, s.length_blocks.symm ▸ hi⟩
    refine ⟨i', ?_, ?_⟩
    · change x ∈ s.blocks.get i'
      rw [s.get_block]
      exact mem_blockSpan.mpr ⟨j, ha, hb, hx⟩
    · intro k hk
      change x ∈ s.blocks.get k at hk
      rw [s.get_block] at hk
      obtain ⟨l, hl, hl', hlx⟩ := mem_blockSpan.mp hk
      rw [block_index_unique p hlx hx] at hl hl'
      apply Fin.ext
      change k.val = i
      have hkBound : k.val + 1 ≤ s.count := by simpa using k.isLt
      apply Nat.le_antisymm
      · by_contra! hik
        exact (not_lt_of_ge ((s.cut_le (show i+1 ≤ k.val by omega) (by omega)).trans hl)) hb
      · by_contra! hki
        exact (not_lt_of_ge ((s.cut_le (show k.val+1 ≤ i by omega) hi.le).trans ha)) hl'

@[simp] theorem CutSelection.coarsen_val {d n : ℕ} {p : Partition d n} (s : CutSelection p) :
    s.coarsen.val = s.blocks := rfl

theorem CutSelection.coarsen_prefix {d n : ℕ} {p : Partition d n} (s : CutSelection p)
    {i : ℕ} (hi : i ≤ s.count) :
    saganSundaram66Prefix s.coarsen.val i = saganSundaram66Prefix p.val (s.cut i) := by
  ext x
  simp only [coarsen_val, mem_prefix]
  constructor
  · rintro ⟨j, hj, hx⟩
    rw [s.get_block] at hx
    obtain ⟨k, _, hk, hkx⟩ := mem_blockSpan.mp hx
    exact ⟨k, lt_of_lt_of_le hk (s.cut_le (show j.val + 1 ≤ i by omega) hi), hkx⟩
  · rintro ⟨j, hj, hx⟩
    obtain ⟨k, hk, hkLeft, hkRight⟩ := s.locate j.isLt
    let k' : Fin s.blocks.length := ⟨k, s.length_blocks.symm ▸ hk⟩
    refine ⟨k', ?_, ?_⟩
    · exact (s.cut_lt_iff hk.le hi).mp (lt_of_le_of_lt hkLeft hj)
    · rw [s.get_block]
      exact mem_blockSpan.mpr ⟨j, hkLeft, hkRight, hx⟩

theorem CutSelection.refines_coarsen {d n : ℕ} {p : Partition d n} (s : CutSelection p) :
    saganSundaram66Refines (some p) (some s.coarsen) := by
  intro i hi hEnd
  have hCount : i < s.count := by simpa [CutSelection.coarsen] using hEnd
  refine ⟨s.cut i, ?_, ?_, (s.coarsen_prefix hCount.le).symm⟩
  · have h := s.increasing 0 i hi hCount.le
    rwa [s.first] at h
  · have h := s.increasing i s.count hCount le_rfl
    rwa [s.last] at h

theorem CutSelection.refines_of_containment {d n : ℕ} {p : Partition d n}
    (s t : CutSelection p)
    (h : ∀ i, 0 < i → i < t.count → ∃ j, 0 < j ∧ j < s.count ∧ s.cut j = t.cut i) :
    saganSundaram66Refines (some s.coarsen) (some t.coarsen) := by
  intro i hi ht
  have hti : i < t.count := by simpa using ht
  obtain ⟨j, hj, hsj, hEq⟩ := h i hi hti
  refine ⟨j, hj, by simpa using hsj, ?_⟩
  rw [s.coarsen_prefix hsj.le, t.coarsen_prefix hti.le, hEq]

private noncomputable def matchingIndex {d n : ℕ} {p q : Partition d n}
    (h : saganSundaram66Refines (some p) (some q)) (i : ℕ) : ℕ :=
  open Classical in
  if hi : i ≤ q.val.length then Nat.find (match_prefix h hi) else p.val.length

private theorem matchingIndex_spec {d n : ℕ} {p q : Partition d n}
    (h : saganSundaram66Refines (some p) (some q)) {i : ℕ} (hi : i ≤ q.val.length) :
    matchingIndex h i ≤ p.val.length ∧
      saganSundaram66Prefix p.val (matchingIndex h i) = saganSundaram66Prefix q.val i := by
  classical
  rw [matchingIndex, dite_eq_left hi]
  exact Nat.find_spec (match_prefix h hi)

noncomputable def selectionOfRefinement {d n : ℕ} {p q : Partition d n}
    (h : saganSundaram66Refines (some p) (some q)) : CutSelection p where
  count := q.val.length
  cut := matchingIndex h
  first := by
    have hi := matchingIndex_spec h (Nat.zero_le _)
    exact Nat.le_antisymm ((prefix_subset_iff p hi.1 (Nat.zero_le _)).mp (by simpa using hi.2.le)) (Nat.zero_le _)
  last := by
    have hi := matchingIndex_spec h (le_rfl : q.val.length ≤ q.val.length)
    refine Nat.le_antisymm hi.1 ((prefix_subset_iff p le_rfl hi.1).mp ?_)
    rw [hi.2, prefix_full, prefix_full]
  increasing i j hij hj := by
    have hI := matchingIndex_spec h (hij.le.trans hj)
    have hJ := matchingIndex_spec h hj
    by_contra! hji
    have hSub := prefix_subset p.val hji
    rw [hI.2, hJ.2] at hSub
    exact (Nat.not_le_of_gt hij) ((prefix_subset_iff q hj (hij.le.trans hj)).mp hSub)
  gap i hi := by
    have hI := matchingIndex_spec h hi.le
    have hJ := matchingIndex_spec h (Nat.succ_le_of_lt hi)
    have hBlock : blockSpan p (matchingIndex h i) (matchingIndex h (i + 1)) = q.val.get ⟨i, hi⟩ := by
      rw [blockSpan, hI.2, hJ.2, prefix_slice q hi]
    have hMod := blockSpan_card_congruent (a := matchingIndex h i) p hJ.1
    rw [hBlock] at hMod
    exact hMod.symm.trans (q.property.1 _ (List.get_mem _ _)).2

theorem coarsen_selectionOfRefinement {d n : ℕ} {p q : Partition d n}
    (h : saganSundaram66Refines (some p) (some q)) : (selectionOfRefinement h).coarsen = q := by
  let s := selectionOfRefinement h
  have hLength : s.coarsen.val.length = q.val.length := s.length_blocks
  apply eq_of_refines_of_length ?_ hLength
  intro i hi hEnd
  refine ⟨i, hi, hLength.symm ▸ hEnd, ?_⟩
  rw [s.coarsen_prefix hEnd.le]
  exact (matchingIndex_spec h hEnd.le).2

def CutSelection.Retains {d n : ℕ} {p : Partition d n} (s : CutSelection p) (x : ℕ) : Prop :=
  ∃ i, 0 < i ∧ i < s.count ∧ s.cut i = x

theorem CutSelection.cut_range {d n : ℕ} {p : Partition d n} {s : CutSelection p}
    {i : ℕ} (hi : 0 < i) (hEnd : i < s.count) : 0 < s.cut i ∧ s.cut i < p.val.length := by
  have hLeft := s.increasing 0 i hi hEnd.le
  have hRight := s.increasing i s.count hEnd le_rfl
  rw [s.first] at hLeft
  rw [s.last] at hRight
  exact ⟨hLeft, hRight⟩

theorem CutSelection.refines_iff_retains {d n : ℕ} {p : Partition d n} (s t : CutSelection p) :
    saganSundaram66Refines (some s.coarsen) (some t.coarsen) ↔
      ∀ x, t.Retains x → s.Retains x := by
  constructor
  · intro h x hx
    obtain ⟨i, hPos, hEnd, rfl⟩ := hx
    obtain ⟨j, hj, hjEnd, hSame⟩ := h i hPos (by simpa using hEnd)
    have hJ : j < s.count := by simpa using hjEnd
    rw [s.coarsen_prefix hJ.le, t.coarsen_prefix hEnd.le] at hSame
    have hs := (s.cut_range hj hJ).2.le
    have ht := (t.cut_range hPos hEnd).2.le
    refine ⟨j, hj, hJ, Nat.le_antisymm ?_ ?_⟩
    · exact (prefix_subset_iff p hs ht).mp hSame.le
    · exact (prefix_subset_iff p ht hs).mp hSame.ge
  · intro h
    exact s.refines_of_containment t (fun i hPos hEnd => h _ ⟨i, hPos, hEnd, rfl⟩)

private theorem refinement_trans {d n : ℕ} {p q r : Partition d n}
    (h : saganSundaram66Refines (some p) (some q))
    (h' : saganSundaram66Refines (some q) (some r)) :
    saganSundaram66Refines (some p) (some r) := (partitionOrder d n).le_trans _ _ _ h h'

noncomputable def CutSelection.comp {d n : ℕ} {p : Partition d n}
    (s : CutSelection p) (t : CutSelection s.coarsen) : CutSelection p :=
  selectionOfRefinement (refinement_trans s.refines_coarsen t.refines_coarsen)

@[simp] theorem CutSelection.comp_coarsen {d n : ℕ} {p : Partition d n}
    (s : CutSelection p) (t : CutSelection s.coarsen) : (s.comp t).coarsen = t.coarsen :=
  coarsen_selectionOfRefinement _

theorem CutSelection.comp_cut {d n : ℕ} {p : Partition d n}
    (s : CutSelection p) (t : CutSelection s.coarsen) {i : ℕ} (hi : i ≤ t.count) :
    (s.comp t).cut i = s.cut (t.cut i) := by
  have hi' : i ≤ t.coarsen.val.length := by simpa using hi
  have ht := t.cut_le hi (le_rfl : t.count ≤ t.count)
  rw [t.last] at ht
  have ht' : t.cut i ≤ s.count := by simpa using ht
  have h := matchingIndex_spec (refinement_trans s.refines_coarsen t.refines_coarsen) hi'
  rw [t.coarsen_prefix hi, s.coarsen_prefix ht'] at h
  change (s.comp t).cut i ≤ p.val.length ∧ _ at h
  have hBound := s.cut_le ht' (le_rfl : s.count ≤ s.count)
  rw [s.last] at hBound
  exact Nat.le_antisymm ((prefix_subset_iff p h.1 hBound).mp h.2.le)
    ((prefix_subset_iff p hBound h.1).mp h.2.ge)

theorem CutSelection.comp_retains {d n : ℕ} {p : Partition d n}
    (s : CutSelection p) (t : CutSelection s.coarsen) {x : ℕ} :
    (s.comp t).Retains x ↔ ∃ i, t.Retains i ∧ s.cut i = x := by
  constructor
  · rintro ⟨i, hPos, hEnd, hEq⟩
    have hEnd' : i < t.count := by simpa [CutSelection.comp, selectionOfRefinement] using hEnd
    exact ⟨t.cut i, ⟨i, hPos, hEnd', rfl⟩, (s.comp_cut t hEnd'.le).symm.trans hEq⟩
  · rintro ⟨i, ⟨j, hPos, hEnd, rfl⟩, hEq⟩
    refine ⟨j, hPos, ?_, (s.comp_cut t hEnd.le).trans hEq⟩
    simpa [CutSelection.comp, selectionOfRefinement] using hEnd

end SaganSundaram
