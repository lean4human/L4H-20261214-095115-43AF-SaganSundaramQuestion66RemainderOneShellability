import SaganShellability.AtomOrder

namespace SaganSundaram

theorem swap_adjacent_lt_iff {n k c : ℕ} (hk : k < n) (hk' : k+1 < n)
    (hc : c ≠ k+1) (i : Fin n) :
    (Equiv.swap (⟨k, hk⟩ : Fin n) ⟨k+1, hk'⟩ i).val < c ↔ i.val < c := by
  unfold Equiv.swap
  change (Equiv.swapCore (⟨k, hk⟩ : Fin n) ⟨k+1, hk'⟩ i).val < c ↔ _
  unfold Equiv.swapCore
  split
  · rename_i he
    rw [he]
    change k+1 < c ↔ k < c
    omega
  · split
    · rename_i he
      rw [he]
      change k < c ↔ k+1 < c
      omega
    · rfl

theorem earlier_atom_common_cover {d n : ℕ} (hd : 0 < d) {a b y : Partition d n}
    (ha : a.val.length = n) (hb : b.val.length = n)
    (hay : saganSundaram66Refines (some a) (some y)) (hby : saganSundaram66Refines (some b) (some y))
    (hLex : toLex (atomLabel a ha) < toLex (atomLabel b hb)) :
    ∃ (a' z : Partition d n) (ha' : a'.val.length = n),
      toLex (atomLabel a' ha') < toLex (atomLabel b hb) ∧
      (some a' : SaganSundaram66Poset d n) ⋖ some z ∧
      (some b : SaganSundaram66Poset d n) ⋖ some z ∧
      saganSundaram66Refines (some z) (some y) := by
  obtain ⟨j, k, hk, hk', hj, hLeft, hRight, hDown⟩ := atom_descent_in_block ha hb hay hby hLex
  let s := selectionOfRefinement hby
  change s.cut j ≤ k at hLeft
  change k+1 < s.cut (j+1) at hRight
  change j < s.count at hj
  let swap := Equiv.swap (⟨k, hk⟩ : Fin n) ⟨k+1, hk'⟩
  let e : Equiv.Perm (Fin n) := swap.trans (Equiv.ofBijective _ (atomLabel_bijective b hb))
  let a' : Partition d n := atomOfPerm e
  have ha' : a'.val.length = n := atomOfPerm_length e
  have hLabel (i : Fin n) : atomLabel a' ha' i = atomLabel b hb (swap i) := atomOfPerm_label e i
  have hEarlier : toLex (atomLabel a' ha') < toLex (atomLabel b hb) := by
    change Pi.Lex (· < ·) (· < ·) (atomLabel a' ha') (atomLabel b hb)
    refine ⟨⟨k, hk⟩, ?_, ?_⟩
    · intro i hi
      have hi' : i.val < k := hi
      rw [hLabel, Equiv.swap_apply_of_ne_of_ne (by intro h; exact (Nat.ne_of_lt hi') (congrArg Fin.val h))
        (by intro h; have eq := congrArg Fin.val h; change i.val = k+1 at eq; omega)]
    · rw [hLabel, Equiv.swap_apply_left]
      exact hDown
  have hPrefix {c : ℕ} (hc : c ≠ k+1) :
      saganSundaram66Prefix a'.val c = saganSundaram66Prefix b.val c := by
    ext x
    rw [atomPrefix_mem a' ha', atomPrefix_mem b hb]
    constructor
    · rintro ⟨i, hi, hEq⟩
      exact ⟨swap i, (swap_adjacent_lt_iff hk hk' hc i).mpr hi, (hLabel i).symm.trans hEq⟩
    · rintro ⟨i, hi, hEq⟩
      have hInv : swap (swap i) = i := Equiv.swap_apply_self _ _ _
      refine ⟨swap i, (swap_adjacent_lt_iff hk hk' hc i).mpr hi, ?_⟩
      rwa [hLabel, hInv]
  have hWidth := Nat.le_of_dvd (show 0 < s.cut (j+1) - (s.cut j+1) by omega)
    (s.width_divisible hj)
  let start := min (k+1) (s.cut (j+1) - d)
  have hStartLo : s.cut j < start := by dsimp [start]; omega
  have hStart : 0 < start := by omega
  have hEndGap : start + d ≤ s.cut (j+1) := by dsimp [start]; omega
  have hRemove : start ≤ k+1 ∧ k+1 < start + d := by dsimp [start]; omega
  have hEnd : start + d ≤ b.val.length := by
    have hBound := s.cut_le (Nat.succ_le_of_lt hj) (le_rfl : s.count ≤ s.count)
    rw [s.last] at hBound
    exact hEndGap.trans hBound
  let w := windowSelection b hStart hEnd (dvd_refl d)
  let z := w.coarsen
  have hzLen : z.val.length = b.val.length - d := w.length_blocks
  have hbCover : (some b : SaganSundaram66Poset d n) ⋖ some z :=
    cover_of_drop hd w.refines_coarsen (by omega)
  have ha'Le : saganSundaram66Refines (some a') (some z) := by
    intro i hi hiEnd
    have hLen : z.val.length = w.count := w.length_blocks
    have hiCount : i < w.count := hLen ▸ hiEnd
    have hKept : w.Retains (w.cut i) := ⟨i, hi, hiCount, rfl⟩
    have hInfo := (window_retains b hStart hEnd (dvd_refl d)).mp hKept
    have hNe : w.cut i ≠ k+1 := by
      intro he
      rw [he] at hInfo
      exact hInfo.2.2 hRemove
    refine ⟨w.cut i, hInfo.1, by omega, ?_⟩
    exact (hPrefix hNe).trans (w.coarsen_prefix hiCount.le).symm
  refine ⟨a', z, ha', hEarlier, cover_of_drop hd ha'Le (by omega), hbCover, ?_⟩
  rw [← coarsen_selectionOfRefinement hby]
  apply (w.refines_iff_retains s).mpr
  rintro x ⟨i, hi, hiEnd, rfl⟩
  apply (window_retains b hStart hEnd (dvd_refl d)).mpr
  have hp := s.increasing 0 i hi hiEnd.le
  have hq := s.increasing i s.count hiEnd le_rfl
  rw [s.first] at hp
  rw [s.last] at hq
  refine ⟨hp, hq, ?_⟩
  intro hIn
  by_cases hij : i ≤ j
  · have hCut := s.cut_le hij hj.le
    exact (not_le_of_gt (lt_of_le_of_lt hCut hStartLo)) hIn.1
  · have hCut := s.cut_le (show j+1 ≤ i by omega) hiEnd.le
    exact (not_lt_of_ge (hEndGap.trans hCut)) hIn.2

end SaganSundaram
