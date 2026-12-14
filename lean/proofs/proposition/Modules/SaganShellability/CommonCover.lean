import SaganShellability.CutWindows
import SaganShellability.WindowMerges

namespace SaganSundaram

theorem window_retains {d n start width x : ℕ} (p : Partition d n)
    (hStart : 0 < start) (hEnd : start + width ≤ p.val.length) (hDiv : d ∣ width) :
    (windowSelection p hStart hEnd hDiv).Retains x ↔
      0 < x ∧ x < p.val.length ∧ ¬ InWindow start width x := by
  change (∃ i, 0 < i ∧ i < p.val.length - width ∧ windowCut start width i = x) ↔ _
  rw [windowCut_range hStart hEnd]
  unfold InWindow
  omega

theorem compact_windowCut {start width i : ℕ} :
    compactCut start width (windowCut start width i) = i := by
  by_cases hi : i < start
  · simp [compactCut, windowCut, hi]
  · have hi' : ¬ i + width < start := by omega
    simp [compactCut, windowCut, hi, hi']

theorem comp_window_retains {d n start width x : ℕ} (p : Partition d n)
    (hStart : 0 < start) (hEnd : start + width ≤ p.val.length) (hDiv : d ∣ width)
    (t : CutSelection (windowSelection p hStart hEnd hDiv).coarsen) :
    ((windowSelection p hStart hEnd hDiv).comp t).Retains x ↔
      0 < x ∧ x < p.val.length ∧ ¬ InWindow start width x ∧ t.Retains (compactCut start width x) := by
  let s := windowSelection p hStart hEnd hDiv
  change (s.comp t).Retains x ↔ _
  rw [s.comp_retains]
  constructor
  · rintro ⟨i, ⟨j, hj, hjEnd, rfl⟩, rfl⟩
    have hi := t.cut_range hj hjEnd
    have hEnd' : t.cut j < s.count := by simpa using hi.2
    have hRetained := (window_retains p hStart hEnd hDiv).mp ⟨t.cut j, hi.1, hEnd', rfl⟩
    refine ⟨hRetained.1, hRetained.2.1, hRetained.2.2, ?_⟩
    change t.Retains (compactCut start width (windowCut start width (t.cut j)))
    rw [compact_windowCut]
    exact ⟨j, hj, hjEnd, rfl⟩
  · rintro ⟨hx, hxEnd, hxSurvives, ht⟩
    obtain ⟨i, _, _, hEq⟩ := (window_retains p hStart hEnd hDiv).mpr ⟨hx, hxEnd, hxSurvives⟩
    change windowCut start width i = x at hEq
    have hIndex : compactCut start width x = i := by rw [← hEq, compact_windowCut]
    exact ⟨i, hIndex ▸ ht, hEq⟩

theorem comp_disjoint_retains {d n a b : ℕ} (p : Partition d n)
    (ha : 0 < a) (haEnd : a + d ≤ p.val.length)
    (hb : 0 < b) (hbEnd : b + d ≤ p.val.length)
    (hDisj : b + d ≤ a ∨ a + d ≤ b) :
    ∃ t : CutSelection (windowSelection p ha haEnd (dvd_refl d)).coarsen,
      t.count = p.val.length - 2 * d ∧
      ∀ x, ((windowSelection p ha haEnd (dvd_refl d)).comp t).Retains x ↔
        0 < x ∧ x < p.val.length ∧ ¬ InWindow a d x ∧ ¬ InWindow b d x := by
  let s := windowSelection p ha haEnd (dvd_refl d)
  let b' := compactCut a d b
  have hLen : s.coarsen.val.length = p.val.length - d := s.length_blocks
  have hb' : 0 < b' := by
    unfold b' compactCut
    rcases hDisj with h | h <;> split <;> omega
  have hbEnd' : b' + d ≤ s.coarsen.val.length := by
    rw [hLen]
    unfold b' compactCut
    rcases hDisj with h | h <;> split <;> omega
  let t := windowSelection s.coarsen hb' hbEnd' (dvd_refl d)
  refine ⟨t, ?_, ?_⟩
  · change s.coarsen.val.length - d = p.val.length - 2 * d
    rw [hLen]
    omega
  · intro x
    rw [comp_window_retains, window_retains]
    have hx : ∀ (h : 0 < x ∧ x < p.val.length ∧ ¬ InWindow a d x),
        0 < compactCut a d x ∧ compactCut a d x < s.coarsen.val.length := by
      intro h
      obtain ⟨i, hi, hiEnd, hEq⟩ := (window_retains p ha haEnd (dvd_refl d)).mpr h
      change windowCut a d i = x at hEq
      rw [← hEq, compact_windowCut]
      exact ⟨hi, by simpa using hiEnd⟩
    constructor
    · rintro ⟨hxPos, hxEnd, hxA, _, _, hxB⟩
      exact ⟨hxPos, hxEnd, hxA, fun h => hxB ((disjoint_window_after_deletion hDisj hxA).mp h)⟩
    · rintro ⟨hxPos, hxEnd, hxA, hxB⟩
      obtain ⟨hPos, hEnd⟩ := hx ⟨hxPos, hxEnd, hxA⟩
      exact ⟨hxPos, hxEnd, hxA, hPos, hEnd,
        fun h => hxB ((disjoint_window_after_deletion hDisj hxA).mpr h)⟩

theorem comp_contained_retains {d n inner outer : ℕ} (p : Partition d n)
    (hInner : 0 < inner) (hEnd : inner + d ≤ p.val.length)
    (hOuter : 0 < outer) (hOuterEnd : outer + 2 * d ≤ p.val.length)
    (hStart : outer ≤ inner) (hFinish : inner + d ≤ outer + 2 * d) :
    ∃ t : CutSelection (windowSelection p hInner hEnd (dvd_refl d)).coarsen,
      t.count = p.val.length - 2 * d ∧
      ∀ x, ((windowSelection p hInner hEnd (dvd_refl d)).comp t).Retains x ↔
        0 < x ∧ x < p.val.length ∧ ¬ InWindow outer (2 * d) x := by
  let s := windowSelection p hInner hEnd (dvd_refl d)
  have hLen : s.coarsen.val.length = p.val.length - d := s.length_blocks
  have hEnd' : outer + d ≤ s.coarsen.val.length := by rw [hLen]; omega
  let t := windowSelection s.coarsen hOuter hEnd' (dvd_refl d)
  refine ⟨t, ?_, ?_⟩
  · change s.coarsen.val.length - d = p.val.length - 2 * d
    rw [hLen]
    omega
  · intro x
    rw [comp_window_retains, window_retains]
    have hx : ∀ (h : 0 < x ∧ x < p.val.length ∧ ¬ InWindow inner d x),
        0 < compactCut inner d x ∧ compactCut inner d x < s.coarsen.val.length := by
      intro h
      obtain ⟨i, hi, hiEnd, hEq⟩ := (window_retains p hInner hEnd (dvd_refl d)).mpr h
      change windowCut inner d i = x at hEq
      rw [← hEq, compact_windowCut]
      exact ⟨hi, by simpa using hiEnd⟩
    constructor
    · rintro ⟨hxPos, hxEnd, hxInner, _, _, hxOuter⟩
      refine ⟨hxPos, hxEnd, fun h => hxOuter ?_⟩
      simpa only [show 2 * d - d = d by omega] using (window_after_deletion hStart hFinish hxInner).mp h
    · rintro ⟨hxPos, hxEnd, hxOuter⟩
      have hxInner : ¬ InWindow inner d x := by
        unfold InWindow at *
        omega
      obtain ⟨hPos, hLast⟩ := hx ⟨hxPos, hxEnd, hxInner⟩
      refine ⟨hxPos, hxEnd, hxInner, hPos, hLast, fun h => hxOuter ?_⟩
      apply (window_after_deletion hStart hFinish hxInner).mpr
      simpa only [show 2 * d - d = d by omega] using h

theorem room_for_overlapping_windows {d n a b : ℕ} {p : Partition d n}
    (s : CutSelection p) (ha : 0 < a) (hAB : a < b) (hOverlap : b < a + d)
    (hbEnd : b + d ≤ p.val.length)
    (hAvoid : ∀ x, s.Retains x → ¬ InWindow a d x ∧ ¬ InWindow b d x) :
    ∃ outer, 0 < outer ∧ outer + 2 * d ≤ p.val.length ∧
      outer ≤ a ∧ b + d ≤ outer + 2 * d ∧ ∀ x, s.Retains x → ¬ InWindow outer (2 * d) x := by
  obtain ⟨j, hj, hLeft, hRight⟩ := s.locate (show b < p.val.length by omega)
  have hRunLeft : s.cut j < a := by
    by_contra! hjLeft
    have hjPos : 0 < j := by
      by_contra! hZero
      rw [Nat.eq_zero_of_le_zero hZero, s.first] at hjLeft
      omega
    exact (hAvoid _ ⟨j, hjPos, hj, rfl⟩).1 ⟨hjLeft, by omega⟩
  have hRunRight : b + d ≤ s.cut (j + 1) := by
    by_contra! hjRight
    have hjEnd : j + 1 < s.count := by
      by_contra! hLast
      have hEq : j + 1 = s.count := by omega
      rw [hEq, s.last] at hjRight
      omega
    exact (hAvoid _ ⟨j + 1, Nat.succ_pos _, hjEnd, rfl⟩).2 ⟨hRight.le, hjRight⟩
  let start := s.cut j + 1
  let width := s.cut (j + 1) - start
  have hWidth : start + width = s.cut (j + 1) := by dsimp [start, width]; omega
  obtain ⟨out, hout, houtEnd, hContains⟩ := overlapping_windows (s.width_divisible hj)
    (show start ≤ a by exact hRunLeft) hAB hOverlap (show b + d ≤ start + width by rwa [hWidth])
  have haIn : InWindow out (2 * d) a := hContains a (Or.inl ⟨le_rfl, by omega⟩)
  have hbIn : InWindow out (2 * d) (b + d - 1) :=
    hContains _ (Or.inr ⟨by omega, by omega⟩)
  have hBound := s.cut_le (Nat.succ_le_of_lt hj) (le_rfl : s.count ≤ s.count)
  rw [hWidth] at houtEnd
  rw [s.last] at hBound
  refine ⟨out, by dsimp [start] at hout; omega, houtEnd.trans hBound, haIn.1, ?_, ?_⟩
  · have := hbIn.2
    omega
  · rintro x ⟨i, _, hiEnd, rfl⟩ hIn
    have hILeft : s.cut j < s.cut i := by
      have := hIn.1
      dsimp [start] at hout
      omega
    have hIRight : s.cut i < s.cut (j + 1) := lt_of_lt_of_le hIn.2 houtEnd
    have hLt := (s.cut_lt_iff hj.le hiEnd.le).mp hILeft
    have hGt := (s.cut_lt_iff hiEnd.le (Nat.succ_le_of_lt hj)).mp hIRight
    omega

theorem upper_cover_of_two_merges {d n : ℕ} (hd : 0 < d) {p q r y : Partition d n}
    (hq : (some p : SaganSundaram66Poset d n) ⋖ some q)
    (hr : (some p : SaganSundaram66Poset d n) ⋖ some r) (hne : q ≠ r)
    (hqy : saganSundaram66Refines (some q) (some y))
    (hry : saganSundaram66Refines (some r) (some y)) :
    ∃ z : Partition d n, (some q : SaganSundaram66Poset d n) ⋖ some z ∧
      (some r : SaganSundaram66Poset d n) ⋖ some z ∧ saganSundaram66Refines (some z) (some y) := by
  wlog hOrder : ∃ a b, a < b ∧
      ∃ (ha : 0 < a) (haEnd : a + d ≤ p.val.length)
        (hb : 0 < b) (hbEnd : b + d ≤ p.val.length),
        (windowSelection p ha haEnd (dvd_refl d)).coarsen = q ∧
        (windowSelection p hb hbEnd (dvd_refl d)).coarsen = r generalizing q r
  · obtain ⟨a, ha, haEnd, haEq⟩ := cover_as_window hd hq
    obtain ⟨b, hb, hbEnd, hbEq⟩ := cover_as_window hd hr
    have hDiff : a ≠ b := by
      intro eq
      subst b
      exact hne (haEq.symm.trans hbEq)
    have hab : b < a := by
      by_contra! hLE
      exact hOrder ⟨a, b, lt_of_le_of_ne hLE hDiff, ha, haEnd, hb, hbEnd, haEq, hbEq⟩
    obtain ⟨z, hzR, hzQ, hzY⟩ := this hr hq hne.symm hry hqy
      ⟨b, a, hab, hb, hbEnd, ha, haEnd, hbEq, haEq⟩
    exact ⟨z, hzQ, hzR, hzY⟩
  obtain ⟨a, b, hab, ha, haEnd, hb, hbEnd, rfl, rfl⟩ := hOrder
  let s := windowSelection p ha haEnd (dvd_refl d)
  let t := windowSelection p hb hbEnd (dvd_refl d)
  let u := selectionOfRefinement ((partitionOrder d n).le_trans _ _ _ s.refines_coarsen hqy)
  have hU : u.coarsen = y := coarsen_selectionOfRefinement _
  have avoids {x : ℕ} (hx : u.Retains x) :
      0 < x ∧ x < p.val.length ∧ ¬ InWindow a d x ∧ ¬ InWindow b d x := by
    have hxA : s.Retains x := (s.refines_iff_retains u).mp (hU.symm ▸ hqy) _ hx
    have hxB : t.Retains x := (t.refines_iff_retains u).mp (hU.symm ▸ hry) _ hx
    obtain ⟨hPos, hEnd, hA⟩ := (window_retains p ha haEnd (dvd_refl d)).mp hxA
    exact ⟨hPos, hEnd, hA, ((window_retains p hb hbEnd (dvd_refl d)).mp hxB).2.2⟩
  have finish (f : CutSelection s.coarsen) (g : CutSelection t.coarsen)
      (hEnough : 2 * d ≤ p.val.length)
      (hFlen : f.count = p.val.length - 2*d) (hGlen : g.count = p.val.length - 2*d)
      (hSame : ∀ x, (s.comp f).Retains x ↔ (t.comp g).Retains x)
      (hBelow : ∀ x, u.Retains x → (s.comp f).Retains x) :
      ∃ z : Partition d n, (some s.coarsen : SaganSundaram66Poset d n) ⋖ some z ∧
        (some t.coarsen : SaganSundaram66Poset d n) ⋖ some z ∧ saganSundaram66Refines (some z) (some y) := by
    have hEq : g.coarsen = f.coarsen := by
      have hLe := ((t.comp g).refines_iff_retains (s.comp f)).mpr (fun x hx => (hSame x).mp hx)
      rw [CutSelection.comp_coarsen, CutSelection.comp_coarsen] at hLe
      exact eq_of_refines_of_length hLe (g.length_blocks.trans (hGlen.trans (hFlen.symm.trans f.length_blocks.symm)))
    have hSLen : s.coarsen.val.length = p.val.length - d := s.length_blocks
    have hTLen : t.coarsen.val.length = p.val.length - d := t.length_blocks
    have hLen : f.coarsen.val.length = p.val.length - 2*d := f.length_blocks.trans hFlen
    refine ⟨f.coarsen, cover_of_drop hd f.refines_coarsen (by omega), ?_, ?_⟩
    · rw [← hEq]
      have hG : g.coarsen.val.length = p.val.length - 2 * d := g.length_blocks.trans hGlen
      exact cover_of_drop hd g.refines_coarsen (by omega)
    · have hLe := ((s.comp f).refines_iff_retains u).mpr hBelow
      rwa [CutSelection.comp_coarsen, hU] at hLe
  by_cases hDisj : a + d ≤ b
  · obtain ⟨f, hf, hF⟩ := comp_disjoint_retains p ha haEnd hb hbEnd (Or.inr hDisj)
    obtain ⟨g, hg, hG⟩ := comp_disjoint_retains p hb hbEnd ha haEnd (Or.inl hDisj)
    refine finish f g (by omega) hf hg (fun x => ?_) (fun x hx => (hF x).mpr (avoids hx))
    rw [hF, hG]
    tauto
  · obtain ⟨outer, hOut, hEnd, hOutLeft, hOutRight, hOutAvoid⟩ :=
      room_for_overlapping_windows u ha hab (Nat.lt_of_not_ge hDisj) hbEnd
        (fun x hx => ⟨(avoids hx).2.2.1, (avoids hx).2.2.2⟩)
    obtain ⟨f, hf, hF⟩ := comp_contained_retains p ha haEnd hOut hEnd hOutLeft (by omega)
    obtain ⟨g, hg, hG⟩ := comp_contained_retains p hb hbEnd hOut hEnd (by omega) hOutRight
    refine finish f g (by omega) hf hg (fun x => (hF x).trans (hG x).symm) (fun x hx => ?_)
    exact (hF x).mpr ⟨(avoids hx).1, (avoids hx).2.1, hOutAvoid x hx⟩

end SaganSundaram
