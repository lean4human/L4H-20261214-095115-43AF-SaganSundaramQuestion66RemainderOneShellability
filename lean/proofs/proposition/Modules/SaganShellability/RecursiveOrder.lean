import Mathlib

namespace SaganSundaram

def FirstDifference {α : Type*} (height : ℕ)
    (earlier : (ℕ → α) → ℕ → α → α → Prop) (a b : ℕ → α) (i : ℕ) : Prop :=
  0 < i ∧ i < height ∧ (∀ j < i, a j = b j) ∧ a i ≠ b i ∧ earlier b i (a i) (b i)

def Preferred {α : Type*} (cover : α → α → Prop)
    (earlier : (ℕ → α) → ℕ → α → α → Prop) (b : ℕ → α) (i : ℕ) (z : α) : Prop :=
  ∃ a, a ≠ b i ∧ cover (b (i - 1)) a ∧ earlier b i a (b i) ∧ cover a z

noncomputable def AtomScore {α : Type*} (cover : α → α → Prop)
    (key : α → ℕ) (bound : ℕ) (path : ℕ → α) : ℕ → α → ℕ
  | 0 => key
  | 1 => key
  | i + 2 => fun z => open Classical in
      if ∃ a, a ≠ path (i + 1) ∧ cover (path i) a ∧
          AtomScore cover key bound path (i + 1) a < AtomScore cover key bound path (i + 1) (path (i + 1)) ∧
          cover a z then key z else bound + key z

def AtomEarlier {α : Type*} (cover : α → α → Prop) (key : α → ℕ) (bound : ℕ)
    (path : ℕ → α) (i : ℕ) (a b : α) : Prop :=
  AtomScore cover key bound path i a < AtomScore cover key bound path i b

theorem score_prefix {α : Type*} (cover : α → α → Prop) (key : α → ℕ) (bound : ℕ)
    {a b : ℕ → α} (i : ℕ) (h : ∀ j < i, a j = b j) :
    AtomScore cover key bound a i = AtomScore cover key bound b i := by
  classical
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 | 1 => rfl
    | j + 2 =>
      have hs := ih (j + 1) (by omega) (fun k hk => h k (by omega))
      have hj := h j (by omega)
      have hj' := h (j + 1) (by omega)
      funext z
      simp only [AtomScore]
      apply ite_cond_congr
      simp only [hj, hj', hs]

theorem score_injective {α : Type*} (cover : α → α → Prop) {key : α → ℕ} {bound : ℕ}
    (hKey : Function.Injective key) (hBound : ∀ a, key a < bound) (path : ℕ → α) (i : ℕ) :
    Function.Injective (AtomScore cover key bound path i) := by
  intro a b h
  match i with
  | 0 | 1 => exact hKey h
  | j + 2 =>
    simp only [AtomScore] at h
    have ha := hBound a
    have hb := hBound b
    apply hKey
    split at h <;> split at h <;> omega

theorem atom_earlier_of_preferred {α : Type*} {cover : α → α → Prop} {key : α → ℕ} {bound : ℕ}
    (hBound : ∀ a, key a < bound) {b : ℕ → α} {i : ℕ} {z w : α} (hi : 0 < i)
    (hz : Preferred cover (AtomEarlier cover key bound) b i z)
    (hw : ¬ Preferred cover (AtomEarlier cover key bound) b i w) :
    AtomEarlier cover key bound b (i + 1) z w := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [Preferred, AtomEarlier, Nat.add_sub_cancel] at hz hw
  simp only [AtomEarlier, AtomScore, ite_eq_left hz, ite_eq_right hw]
  have h := hBound z
  omega

/-- The chain comparison for a recursive atom ordering. Indices zero and
`height` are the two endpoints. The preference rule puts successors above
an earlier atom in the parent interval first. -/
theorem ridge_of_recursive_order {α : Type*} [LE α] {height : ℕ}
    {valid : (ℕ → α) → Prop} {cover : α → α → Prop}
    {earlier : (ℕ → α) → ℕ → α → α → Prop}
    (common_top : ∀ {a b}, valid a → valid b → a height = b height)
    (prefer : ∀ {b i z}, valid b → 0 < i → i + 1 < height →
      Preferred cover earlier b i z → ¬ Preferred cover earlier b i (b (i + 1)) →
      earlier b (i + 1) z (b (i + 1)))
    (common_cover : ∀ {a b i t}, valid a → valid b →
      FirstDifference height earlier a b i → i < t → t ≤ height → a t = b t →
      ∃ z, Preferred cover earlier b i z ∧ cover (b i) z ∧ z ≤ b t)
    (replace : ∀ {b i x}, valid b → 0 < i → i < height →
      cover (b (i - 1)) x → cover x (b (i + 1)) →
      ∃ c, valid c ∧ c i = x ∧ ∀ j, j ≠ i → c j = b j)
    (splice : ∀ {b i t z}, valid b → i < t → t ≤ height → cover (b i) z → z ≤ b t →
      ∃ c, valid c ∧ c (i + 1) = z ∧ (∀ j ≤ i, c j = b j) ∧ (∀ j ≥ t, c j = b j))
    {a b : ℕ → α} (ha : valid a) (hb : valid b)
    (hab : ∃ i, FirstDifference height earlier a b i) :
    ∃ c, valid c ∧ ∃ i, FirstDifference height earlier c b i ∧
      a i ≠ b i ∧ ∀ j, j ≠ i → c j = b j := by
  classical
  have descend (remaining : ℕ) : ∀ a' i, valid a' →
      FirstDifference height earlier a' b i → height - i = remaining →
      (∀ j, a j = b j → a' j = b j) →
      ∃ c, valid c ∧ ∃ i, FirstDifference height earlier c b i ∧
        a i ≠ b i ∧ ∀ j, j ≠ i → c j = b j := by
    induction remaining using Nat.strong_induction_on with
    | h remaining ih =>
      intro a' i ha' hd hRemaining keep
      obtain ⟨hi, hiHeight, hPrefix, hNe, hEarlier⟩ := hd
      by_cases hPreferred : Preferred cover earlier b i (b (i + 1))
      · obtain ⟨x, hXne, hXprev, hXearlier, hXnext⟩ := hPreferred
        obtain ⟨c, hc, hcI, hcElse⟩ := replace hb hi hiHeight hXprev hXnext
        refine ⟨c, hc, i, ⟨hi, hiHeight, ?_, ?_, ?_⟩, fun h => hNe (keep i h), hcElse⟩
        · exact fun j hj => hcElse j (Nat.ne_of_lt hj)
        · rwa [hcI]
        · rwa [hcI]
      · have meet : ∃ t, i < t ∧ a' t = b t :=
          ⟨height, hiHeight, common_top ha' hb⟩
        let t := Nat.find meet
        have ht : i < t ∧ a' t = b t := Nat.find_spec meet
        have htHeight : t ≤ height := Nat.find_min' meet ⟨hiHeight, common_top ha' hb⟩
        obtain ⟨z, hzPreferred, hzCover, hzLe⟩ :=
          common_cover ha' hb ⟨hi, hiHeight, hPrefix, hNe, hEarlier⟩ ht.1 htHeight ht.2
        obtain ⟨c, hc, hcZ, hcPrefix, hcSuffix⟩ := splice hb ht.1 htHeight hzCover hzLe
        have hzNe : z ≠ b (i + 1) := fun h => hPreferred (h ▸ hzPreferred)
        have hStrict : i + 1 < t := by
          have hWeak : i + 1 ≤ t := ht.1
          exact lt_of_le_of_ne hWeak (fun h => hzNe (hcZ.symm.trans (hcSuffix _ (h ▸ le_rfl))))
        apply ih (height - (i + 1)) (by omega) c (i + 1) hc ?_ rfl
        · intro j hj
          by_cases hLeft : j ≤ i
          · exact hcPrefix j hLeft
          · have hRight : t ≤ j := by
              by_contra! hjt
              exact (Nat.find_min meet hjt) ⟨by omega, keep j hj⟩
            exact hcSuffix j hRight
        · refine ⟨by omega, lt_of_lt_of_le hStrict htHeight, ?_, ?_, ?_⟩
          · exact fun j hj => hcPrefix j (by omega)
          · rwa [hcZ]
          · rw [hcZ]
            exact prefer hb hi (lt_of_lt_of_le hStrict htHeight) hzPreferred hPreferred
  obtain ⟨i, hi⟩ := hab
  exact descend (height - i) a i ha hi rfl fun _ eq => eq

end SaganSundaram
