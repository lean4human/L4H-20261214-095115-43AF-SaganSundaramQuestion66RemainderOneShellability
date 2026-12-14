import SaganShellability.RecursiveOrder

namespace SaganSundaram

structure RankedBounds (α : Type*) [PartialOrder α] where
  bottom : α
  top : α
  bottom_le : ∀ x, bottom ≤ x
  le_top : ∀ x, x ≤ top
  rank : α → ℕ
  rank_bottom : rank bottom = 0
  strict : StrictMono rank
  cover_rank : ∀ {a b}, a ⋖ b → rank b = rank a + 1

def RankedBounds.height {α : Type*} [PartialOrder α] (r : RankedBounds α) : ℕ := r.rank r.top

structure RankedBounds.Path {α : Type*} [PartialOrder α] (r : RankedBounds α) (f : ℕ → α) : Prop where
  first : f 0 = r.bottom
  last : ∀ k ≥ r.height, f k = r.top
  step : ∀ k < r.height, f k ⋖ f (k + 1)

variable {α : Type*} [PartialOrder α] (r : RankedBounds α)

theorem RankedBounds.eq_of_le_of_rank_eq {x y : α} (h : x ≤ y) (heq : r.rank x = r.rank y) : x = y := by
  by_contra hne
  exact (r.strict (lt_of_le_of_ne h hne)).ne heq

theorem RankedBounds.le_of_comparable_rank {x y : α} (h : x ≤ y ∨ y ≤ x)
    (hRank : r.rank x ≤ r.rank y) : x ≤ y := by
  rcases h with h | h
  · exact h
  · have eq := r.eq_of_le_of_rank_eq h (Nat.le_antisymm (r.strict.monotone h) hRank)
    exact eq.ge

theorem RankedBounds.Path.rank_eq {r : RankedBounds α} {f : ℕ → α} (hf : r.Path f)
    {i : ℕ} (hi : i ≤ r.height) : r.rank (f i) = i := by
  induction i with
  | zero => rw [hf.first, r.rank_bottom]
  | succ i ih =>
    rw [r.cover_rank (hf.step i hi), ih (Nat.le_of_succ_le hi)]

theorem RankedBounds.Path.monotoneOn {r : RankedBounds α} {f : ℕ → α} (hf : r.Path f)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r.height) : f i ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact (ih (by omega)).trans (hf.step k (by omega)).le

theorem RankedBounds.Path.replace {r : RankedBounds α} {b : ℕ → α} (hb : r.Path b)
    {i : ℕ} {x : α} (hi : 0 < i) (hiEnd : i < r.height)
    (hBefore : b (i - 1) ⋖ x) (hAfter : x ⋖ b (i + 1)) :
    ∃ c, r.Path c ∧ c i = x ∧ ∀ j, j ≠ i → c j = b j := by
  let c j := if j = i then x else b j
  refine ⟨c, ⟨?_, ?_, ?_⟩, by simp [c], fun j hj => by simp [c, hj]⟩
  · simpa [c, show 0 ≠ i by omega] using hb.first
  · intro j hj
    simpa [c, show j ≠ i by omega] using hb.last j hj
  · intro j hj
    by_cases hHere : j = i
    · subst j
      simpa [c] using hAfter
    by_cases hNext : j + 1 = i
    · simpa [c, hHere, hNext, show i - 1 = j by omega] using hBefore
    · simpa [c, hHere, hNext] using hb.step j hj

theorem RankedBounds.segment [Finite α] {x y : α} (hle : x ≤ y) :
    ∃ f : ℕ → α, f (r.rank x) = x ∧ f (r.rank y) = y ∧
      ∀ k, r.rank x ≤ k → k < r.rank y → f k ⋖ f (k + 1) := by
  have build (dist : ℕ) : ∀ x y, x ≤ y → r.rank y - r.rank x = dist →
      ∃ f : ℕ → α, f (r.rank x) = x ∧ f (r.rank y) = y ∧
        ∀ k, r.rank x ≤ k → k < r.rank y → f k ⋖ f (k + 1) := by
    induction dist using Nat.strong_induction_on with
    | h dist ih =>
      intro x y hle hdist
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact ⟨fun _ => x, rfl, rfl, fun k hk hk' => (not_lt_of_ge hk hk').elim⟩
      obtain ⟨z, hz, hzy⟩ := exists_covBy_le_of_lt hlt
      have hNext := r.cover_rank hz
      have hBound := r.strict.monotone hzy
      obtain ⟨f, hFirst, hLast, hStep⟩ := ih _ (by omega) z y hzy rfl
      let g k := if k = r.rank x then x else f k
      refine ⟨g, by simp [g], ?_, ?_⟩
      · simpa [g, show r.rank y ≠ r.rank x by omega] using hLast
      · intro k hk hk'
        by_cases hAt : k = r.rank x
        · have hzNe : r.rank z ≠ r.rank x := by omega
          simpa [g, hAt, ← hNext, hzNe, hFirst] using hz
        · simpa [g, hAt, show k + 1 ≠ r.rank x by omega] using hStep k (by omega) hk'
  exact build _ x y hle rfl

theorem RankedBounds.Path.splice [Finite α] {r : RankedBounds α} {b : ℕ → α} (hb : r.Path b)
    {i t : ℕ} {z : α} (hi : i < t) (ht : t ≤ r.height)
    (hz : b i ⋖ z) (hzy : z ≤ b t) :
    ∃ c, r.Path c ∧ c (i + 1) = z ∧ (∀ j ≤ i, c j = b j) ∧ (∀ j ≥ t, c j = b j) := by
  obtain ⟨f, hFirst, hLast, hStep⟩ := r.segment hzy
  have hzr : r.rank z = i + 1 := (r.cover_rank hz).trans (congrArg (· + 1) (hb.rank_eq (hi.le.trans ht)))
  have htr := hb.rank_eq ht
  rw [hzr] at hFirst hStep
  rw [htr] at hLast hStep
  let c k := if k ≤ i ∨ t ≤ k then b k else f k
  have hcLeft : ∀ j ≤ i, c j = b j := fun _ hj => ite_eq_left (Or.inl hj)
  have hcRight : ∀ j ≥ t, c j = b j := fun _ hj => ite_eq_left (Or.inr hj)
  have hcMiddle : ∀ j, i + 1 ≤ j → j ≤ t → c j = f j := by
    intro j hj hj'
    rcases eq_or_lt_of_le hj' with rfl | hlt
    · exact (hcRight j le_rfl).trans hLast.symm
    · exact ite_eq_right (by omega)
  refine ⟨c, ⟨?_, ?_, ?_⟩, (hcMiddle _ le_rfl hi).trans hFirst, hcLeft, hcRight⟩
  · exact (hcLeft 0 (Nat.zero_le _)).trans hb.first
  · intro j hj
    exact (hcRight j (ht.trans hj)).trans (hb.last j hj)
  · intro j hj
    rcases Nat.lt_trichotomy j i with hBefore | rfl | hAfter
    · simpa only [hcLeft j hBefore.le, hcLeft (j + 1) hBefore] using hb.step j hj
    · simpa only [hcLeft j le_rfl, hcMiddle (j + 1) le_rfl hi, hFirst] using hz
    · by_cases hEnd : t ≤ j
      · simpa only [hcRight j hEnd, hcRight (j + 1) (by omega)] using hb.step j hj
      · rw [hcMiddle j (by omega) (by omega), hcMiddle (j + 1) (by omega) (by omega)]
        exact hStep j hAfter (by omega)

end SaganSundaram
