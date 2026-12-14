import SaganShellability.AtomWords
import SaganShellability.CommonCover

namespace SaganSundaram

theorem atom_prefixes_match {d n : ℕ} {a b y : Partition d n}
    (ha : a.val.length = n) (hb : b.val.length = n)
    (hay : saganSundaram66Refines (some a) (some y)) (hby : saganSundaram66Refines (some b) (some y))
    {i : ℕ} (hi : i ≤ y.val.length) :
    saganSundaram66Prefix a.val ((selectionOfRefinement hby).cut i) =
      saganSundaram66Prefix b.val ((selectionOfRefinement hby).cut i) := by
  let s := selectionOfRefinement hby
  have hB := s.coarsen_prefix hi
  rw [coarsen_selectionOfRefinement] at hB
  obtain ⟨j, hj, hA⟩ := match_prefix hay hi
  have hBound := s.cut_le hi (le_rfl : s.count ≤ s.count)
  change s.cut i ≤ s.cut s.count at hBound
  rw [s.last] at hBound
  have hEq := congrArg Finset.card (hA.trans hB)
  have hj' : j ≤ n := by simpa only [ha] using hj
  have hCut' : s.cut i ≤ n := by simpa only [hb] using hBound
  rw [prefix_card_atom a ha hj', prefix_card_atom b hb hCut'] at hEq
  change saganSundaram66Prefix a.val (s.cut i) = _
  have hMatch := hA.trans hB
  rw [hEq] at hMatch
  exact hMatch

theorem exists_adjacent_descent {n : ℕ} (f : Fin n → Fin n) {i j : Fin n}
    (hij : i < j) (hInv : f j < f i) :
    ∃ k : ℕ, i.val ≤ k ∧ k < j.val ∧
      ∃ (hk : k < n) (hk' : k+1 < n), f ⟨k+1, hk'⟩ < f ⟨k, hk⟩ := by
  by_contra! hNo
  have monotone {k : Fin n} (hi : i ≤ k) (hj : k ≤ j) : f i ≤ f k := by
    have hm (v : ℕ) : ∀ (hv : v < n), i.val ≤ v → v ≤ j.val → f i ≤ f ⟨v, hv⟩ := by
      induction v with
      | zero =>
        intro hv hi _
        have he : i = ⟨0, hv⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
        rw [← he]
      | succ v ih =>
        intro hv hi hj
        by_cases hEq : i.val = v+1
        · rw [← show i = ⟨v+1, hv⟩ from Fin.ext hEq]
        · have hV : v < n := by omega
          have hLe : i.val ≤ v := by omega
          have hEnd : v < j.val := by omega
          exact (ih hV hLe (by omega)).trans (hNo v hLe hEnd hV hv)
    exact hm k.val k.isLt hi hj
  exact (not_lt_of_ge (monotone hij.le le_rfl)) hInv

theorem atom_descent_in_block {d n : ℕ} {a b y : Partition d n}
    (ha : a.val.length = n) (hb : b.val.length = n)
    (hay : saganSundaram66Refines (some a) (some y)) (hby : saganSundaram66Refines (some b) (some y))
    (hLex : toLex (atomLabel a ha) < toLex (atomLabel b hb)) :
    ∃ (j : ℕ) (k : ℕ) (hk : k < n) (hk' : k+1 < n), j < y.val.length ∧
      (selectionOfRefinement hby).cut j ≤ k ∧ k+1 < (selectionOfRefinement hby).cut (j+1) ∧
      atomLabel b hb ⟨k+1, hk'⟩ < atomLabel b hb ⟨k, hk⟩ := by
  change Pi.Lex (· < ·) (· < ·) (atomLabel a ha) (atomLabel b hb) at hLex
  obtain ⟨i, hBefore, hInv⟩ := hLex
  let s := selectionOfRefinement hby
  have hiLen : i.val < b.val.length := hb.symm ▸ i.isLt
  obtain ⟨j, hj, hLeft, hRight⟩ := s.locate hiLen
  obtain ⟨v, hv⟩ := (atomLabel_bijective b hb).2 (atomLabel a ha i)
  have hvGT : i < v := by
    rcases lt_trichotomy v i with hvlt | heq | hvgt
    · have he := (atomLabel_bijective a ha).1 ((hBefore v hvlt).trans hv)
      exact (hvlt.ne he).elim
    · rw [heq] at hv
      exact (hInv.ne hv.symm).elim
    · exact hvgt
  have hvRight : v.val < s.cut (j+1) := by
    have hvIn : atomLabel a ha i ∈ saganSundaram66Prefix a.val (s.cut (j+1)) :=
      (atomPrefix_mem a ha).mpr ⟨i, hRight, rfl⟩
    rw [atom_prefixes_match ha hb hay hby (Nat.succ_le_of_lt hj)] at hvIn
    obtain ⟨w, hW, hWEq⟩ := (atomPrefix_mem b hb).mp hvIn
    rwa [(atomLabel_bijective b hb).1 (hWEq.trans hv.symm)] at hW
  have hSmaller : atomLabel b hb v < atomLabel b hb i := hv ▸ hInv
  obtain ⟨k, hik, hkv, hkn, hkNext, hDown⟩ := exists_adjacent_descent (atomLabel b hb) hvGT hSmaller
  exact ⟨j, k, hkn, hkNext, hj, hLeft.trans hik, lt_of_le_of_lt hkv hvRight, hDown⟩

end SaganSundaram
