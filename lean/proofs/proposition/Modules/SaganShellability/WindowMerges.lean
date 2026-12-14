import SaganShellability.Coarsening

namespace SaganSundaram

def windowCut (start width i : ℕ) : ℕ := if i < start then i else i + width

theorem windowCut_increasing {start width i j : ℕ} (h : i < j) :
    windowCut start width i < windowCut start width j := by
  unfold windowCut
  split <;> split <;> omega

theorem windowCut_range {start width n x : ℕ} (hStart : 0 < start) (hEnd : start + width ≤ n) :
    (∃ i, 0 < i ∧ i < n - width ∧ windowCut start width i = x) ↔
      0 < x ∧ x < n ∧ (x < start ∨ start + width ≤ x) := by
  constructor
  · rintro ⟨i, hi, hLast, rfl⟩
    unfold windowCut
    split <;> omega
  · rintro ⟨hx, hxLast, hxSide⟩
    rcases hxSide with hBefore | hAfter
    · exact ⟨x, hx, by omega, ite_eq_left hBefore⟩
    · refine ⟨x - width, by omega, by omega, ?_⟩
      unfold windowCut
      rw [ite_eq_right (by omega)]
      omega

def windowSelection {d n : ℕ} (p : Partition d n) {start width : ℕ}
    (hStart : 0 < start) (hEnd : start + width ≤ p.val.length) (hDiv : d ∣ width) : CutSelection p where
  count := p.val.length - width
  cut := windowCut start width
  first := by simp [windowCut, hStart]
  last := by
    unfold windowCut
    rw [ite_eq_right (by omega)]
    omega
  increasing _ _ hij _ := windowCut_increasing hij
  gap i _ := by
    unfold windowCut
    by_cases hi : i < start <;> by_cases hj : i + 1 < start
    · simpa [hi, hj] using (Nat.ModEq.rfl : 1 ≡ 1 [MOD d])
    · simp only [hi, hj, ite_true, ite_false]
      rw [show i + 1 + width - i = 1 + width by omega]
      simpa using (Nat.ModEq.rfl (a := 1)).add (Nat.modEq_zero_iff_dvd.mpr hDiv)
    · omega
    · simp only [hi, hj, ite_false]
      rw [show i + 1 + width - (i + width) = 1 by omega]

theorem CutSelection.exists_wide_gap {d n : ℕ} {p : Partition d n} (s : CutSelection p)
    (hLen : s.count < p.val.length) : ∃ i < s.count, s.cut i + 1 < s.cut (i + 1) := by
  by_contra! hNo
  have unit {i : ℕ} (hi : i ≤ s.count) : s.cut i = i := by
    induction i with
    | zero => exact s.first
    | succ i ih =>
      have ha := hNo i (by omega)
      have hb := s.increasing i (i + 1) (Nat.lt_succ_self _) hi
      have hEq := ih (by omega)
      omega
  have h := unit (le_rfl : s.count ≤ s.count)
  rw [s.last] at h
  omega

theorem CutSelection.width_divisible {d n : ℕ} {p : Partition d n} (s : CutSelection p)
    {i : ℕ} (hi : i < s.count) : d ∣ s.cut (i + 1) - (s.cut i + 1) := by
  have hh : 1 ≤ s.cut (i + 1) - s.cut i := by
    have := s.increasing i (i + 1) (Nat.lt_succ_self _) hi
    omega
  have h := (Nat.modEq_iff_dvd' hh).mp ((s.gap _ hi).symm)
  rwa [Nat.sub_sub] at h

theorem exists_single_merge {d n : ℕ} {p q : Partition d n}
    (h : saganSundaram66Refines (some p) (some q)) (hlt : q.val.length < p.val.length) :
    ∃ (start : ℕ) (hStart : 0 < start) (hEnd : start + d ≤ p.val.length),
      saganSundaram66Refines
        (some (windowSelection p hStart hEnd (dvd_refl d)).coarsen) (some q) := by
  let s := selectionOfRefinement h
  obtain ⟨j, hj, hWide⟩ := s.exists_wide_gap hlt
  let start := s.cut j + 1
  have hStart : 0 < start := Nat.succ_pos _
  have hGap : start + d ≤ s.cut (j + 1) := by
    have hDvd := s.width_divisible hj
    have hPos : 0 < s.cut (j + 1) - (s.cut j + 1) := by omega
    have hLe := Nat.le_of_dvd hPos hDvd
    omega
  have hEnd : start + d ≤ p.val.length := by
    have hBound := s.cut_le (Nat.succ_le_of_lt hj) (le_rfl : s.count ≤ s.count)
    rw [s.last] at hBound
    exact hGap.trans hBound
  refine ⟨start, hStart, hEnd, ?_⟩
  rw [← coarsen_selectionOfRefinement h]
  apply CutSelection.refines_of_containment
  intro i hi hiEnd
  apply (windowCut_range hStart hEnd).mpr
  have hp := s.increasing 0 i hi hiEnd.le
  have hq := s.increasing i s.count hiEnd le_rfl
  rw [s.first] at hp
  rw [s.last] at hq
  refine ⟨hp, hq, ?_⟩
  rcases Nat.le_total i j with hij | hji
  · exact Or.inl (lt_of_le_of_lt (s.cut_le hij hj.le) (Nat.lt_succ_self _))
  · by_cases hEq : i = j
    · exact Or.inl (hEq ▸ Nat.lt_succ_self _)
    · exact Or.inr (hGap.trans (s.cut_le (show j + 1 ≤ i by omega) hiEnd.le))

theorem less_length_of_refinement {d n : ℕ} {p q : Partition d n}
    (h : (some p : SaganSundaram66Poset d n) < some q) : q.val.length < p.val.length := by
  refine lt_of_le_of_ne (refinement_length h.le) ?_
  intro hEq
  have eq := eq_of_refines_of_length h.le hEq.symm
  exact h.ne (congrArg some eq)

theorem length_drop_ge {d n : ℕ} {p q : Partition d n}
    (h : (some p : SaganSundaram66Poset d n) < some q) : d ≤ p.val.length - q.val.length := by
  have hLen := less_length_of_refinement h
  have hMod := (block_count_congruent q).symm.trans (block_count_congruent p)
  exact Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hLen.le).mp hMod)

theorem cover_of_drop {d n : ℕ} (hd : 0 < d) {p q : Partition d n}
    (h : saganSundaram66Refines (some p) (some q))
    (hLen : p.val.length = q.val.length + d) : (some p : SaganSundaram66Poset d n) ⋖ some q := by
  have hLt : (some p : SaganSundaram66Poset d n) < some q := by
    apply lt_of_le_of_ne h
    intro hEq
    have : p = q := Option.some.inj hEq
    rw [this] at hLen
    omega
  refine ⟨hLt, ?_⟩
  intro r hpr hrq
  cases r with
  | none => exact hpr.le
  | some r =>
    have hp := length_drop_ge hpr
    have hq := length_drop_ge hrq
    have hprLen := less_length_of_refinement hpr
    have hrqLen := less_length_of_refinement hrq
    omega

theorem cover_as_window {d n : ℕ} (hd : 0 < d) {p q : Partition d n}
    (h : (some p : SaganSundaram66Poset d n) ⋖ some q) :
    ∃ (start : ℕ) (hStart : 0 < start) (hEnd : start + d ≤ p.val.length),
      (windowSelection p hStart hEnd (dvd_refl d)).coarsen = q := by
  obtain ⟨start, hStart, hEnd, hLe⟩ := exists_single_merge h.le (less_length_of_refinement h.lt)
  let s := windowSelection p hStart hEnd (dvd_refl d)
  have hLen : s.coarsen.val.length = p.val.length - d := s.length_blocks
  have hNe : s.coarsen ≠ p := by
    intro eq
    rw [eq] at hLen
    omega
  rcases h.eq_or_eq s.refines_coarsen hLe with hEq | hEq
  · exact (hNe (Option.some.inj hEq)).elim
  · exact ⟨start, hStart, hEnd, Option.some.inj hEq⟩

theorem cover_drop {d n : ℕ} (hd : 0 < d) {p q : Partition d n}
    (h : (some p : SaganSundaram66Poset d n) ⋖ some q) : p.val.length = q.val.length + d := by
  obtain ⟨start, hs, he, rfl⟩ := cover_as_window hd h
  have : (windowSelection p hs he (dvd_refl d)).coarsen.val.length = p.val.length - d :=
    (windowSelection p hs he (dvd_refl d)).length_blocks
  omega

end SaganSundaram
