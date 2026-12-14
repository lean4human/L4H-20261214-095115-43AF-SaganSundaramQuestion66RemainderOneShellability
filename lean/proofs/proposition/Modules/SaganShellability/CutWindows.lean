import Mathlib

namespace SaganSundaram

def InWindow (start length cut : Nat) : Prop := start ≤ cut ∧ cut < start + length

/-- In a run whose length is a multiple of `d`, two overlapping windows
of length `d` are contained together in a window of length `2 * d`. -/
theorem overlapping_windows
    {d runStart runLength a b : Nat} (hMultiple : d ∣ runLength)
    (ha : runStart ≤ a) (hb : a < b)
    (hOverlap : b < a + d) (hInside : b + d ≤ runStart + runLength) :
    ∃ start, runStart ≤ start ∧ start + 2 * d ≤ runStart + runLength ∧
      ∀ cut, InWindow a d cut ∨ InWindow b d cut → InWindow start (2 * d) cut := by
  obtain ⟨k, hk⟩ := hMultiple
  have hSteps : 2 ≤ k := by
    cases k with
    | zero =>
      simp at hk
      omega
    | succ k =>
      cases k with
      | zero =>
        simp at hk
        omega
      | succ k => omega
  have hLength : 2 * d ≤ runLength := by
    calc
      2 * d = d * 2 := Nat.mul_comm _ _
      _ ≤ d * k := Nat.mul_le_mul_left d hSteps
      _ = runLength := hk.symm
  let start := min a (runStart + runLength - 2 * d)
  refine ⟨start, ?_, ?_, ?_⟩
  · dsimp [start]
    exact Nat.le_min.mpr ⟨ha, by omega⟩
  · have h := Nat.min_le_right a (runStart + runLength - 2 * d)
    dsimp [start]
    omega
  · intro cut h
    rcases Nat.le_total a (runStart + runLength - 2 * d) with hLeft | hRight
    · simpa only [start, Nat.min_eq_left hLeft] using
        (show InWindow a (2 * d) cut from by
          rcases h with h | h <;> unfold InWindow at * <;> omega)
    · simpa only [start, Nat.min_eq_right hRight] using
        (show InWindow (runStart + runLength - 2 * d) (2 * d) cut from by
          rcases h with h | h <;> unfold InWindow at * <;> omega)

/-- The position of a surviving cut after deletion of a window. -/
def compactCut (start length cut : Nat) : Nat :=
  if cut < start then cut else cut - length

/-- Removing an inner window from a containing window leaves one window in
the order on surviving cuts. This includes a deletion at either endpoint. -/
theorem window_after_deletion {outer inner d span cut : Nat}
    (hStart : outer ≤ inner) (hFinish : inner + d ≤ outer + span)
    (hSurvives : ¬ InWindow inner d cut) :
    InWindow outer span cut ↔ InWindow outer (span - d) (compactCut inner d cut) := by
  unfold compactCut
  unfold InWindow at *
  split <;> omega

theorem disjoint_window_after_deletion {start deleted d span cut : Nat}
    (hDisjoint : start + span ≤ deleted ∨ deleted + d ≤ start)
    (hSurvives : ¬ InWindow deleted d cut) :
    InWindow start span cut ↔
      InWindow (compactCut deleted d start) span (compactCut deleted d cut) := by
  unfold compactCut
  unfold InWindow at *
  rcases hDisjoint with hBefore | hAfter <;> split <;> split <;> omega

end SaganSundaram
