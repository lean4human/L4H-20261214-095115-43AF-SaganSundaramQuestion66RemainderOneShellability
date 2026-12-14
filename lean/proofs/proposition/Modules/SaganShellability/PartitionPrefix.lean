import Target

namespace SaganSundaram

abbrev Partition (d n : ℕ) := {blocks : List (Finset (Fin n)) //
  (∀ block ∈ blocks, block.Nonempty ∧ block.card % d = 1 % d) ∧
    ∀ x : Fin n, ∃! i : Fin blocks.length, x ∈ blocks.get i}

private theorem mem_block_union {α : Type*} [DecidableEq α] (blocks : List (Finset α)) (x : α) :
    x ∈ blocks.foldr (· ∪ ·) ∅ ↔ ∃ block ∈ blocks, x ∈ block := by
  induction blocks with
  | nil => simp
  | cons block blocks ih => simp [ih, or_and_right, exists_or]

theorem mem_prefix {n : ℕ} {blocks : List (Finset (Fin n))} {i : ℕ} {x : Fin n} :
    x ∈ saganSundaram66Prefix blocks i ↔ ∃ j : Fin blocks.length, j.val < i ∧ x ∈ blocks.get j := by
  rw [saganSundaram66Prefix, mem_block_union]
  constructor
  · rintro ⟨block, hBlock, hX⟩
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hBlock
    have hjBoth : j < i ∧ j < blocks.length := by simpa only [List.length_take, Nat.lt_min] using hj
    refine ⟨⟨j, hjBoth.2⟩, hjBoth.1, ?_⟩
    change x ∈ blocks[j]'hjBoth.2
    rw [List.getElem_take] at hjEq
    rwa [hjEq]
  · rintro ⟨j, hj, hX⟩
    refine ⟨blocks.get j, ?_, hX⟩
    exact List.mem_iff_getElem.mpr ⟨j, by simp [hj, j.isLt], by simp⟩

theorem block_index_unique {d n : ℕ} (p : Partition d n) {x : Fin n}
    {i j : Fin p.val.length} (hi : x ∈ p.val.get i) (hj : x ∈ p.val.get j) : i = j := by
  obtain ⟨k, _, unique⟩ := p.property.2 x
  exact (unique i hi).trans (unique j hj).symm

theorem prefix_subset {n : ℕ} (blocks : List (Finset (Fin n))) {i j : ℕ} (h : i ≤ j) :
    saganSundaram66Prefix blocks i ⊆ saganSundaram66Prefix blocks j := by
  intro x hx
  obtain ⟨k, hk, hx⟩ := mem_prefix.mp hx
  exact mem_prefix.mpr ⟨k, lt_of_lt_of_le hk h, hx⟩

theorem prefix_strict {d n : ℕ} (p : Partition d n) {i j : ℕ}
    (hij : i < j) (hj : j ≤ p.val.length) :
    saganSundaram66Prefix p.val i ⊂ saganSundaram66Prefix p.val j := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨prefix_subset p.val hij.le, ?_⟩
  let k : Fin p.val.length := ⟨i, lt_of_lt_of_le hij hj⟩
  obtain ⟨x, hx⟩ := (p.property.1 _ (List.get_mem _ _)).1
  intro eq
  have hIn : x ∈ saganSundaram66Prefix p.val j := mem_prefix.mpr ⟨k, hij, hx⟩
  rw [← eq] at hIn
  obtain ⟨l, hl, hlX⟩ := mem_prefix.mp hIn
  have hEq : l = k := block_index_unique p hlX hx
  rw [hEq] at hl
  exact (Nat.lt_irrefl i) hl

theorem prefix_slice {d n : ℕ} (p : Partition d n) {i : ℕ} (h : i < p.val.length) :
    saganSundaram66Prefix p.val (i + 1) \ saganSundaram66Prefix p.val i = p.val.get ⟨i, h⟩ := by
  ext x
  simp only [Finset.mem_sdiff, mem_prefix]
  constructor
  · intro ⟨⟨j, hj, hx⟩, hOutside⟩
    have hj' : j.val = i := by
      by_contra! hne
      exact hOutside ⟨j, by omega, hx⟩
    have eq : j = ⟨i, h⟩ := Fin.ext hj'
    rwa [eq] at hx
  · intro hx
    refine ⟨⟨⟨i, h⟩, Nat.lt_succ_self i, hx⟩, ?_⟩
    rintro ⟨j, hj, hjX⟩
    have hEq := block_index_unique p hjX hx
    rw [hEq] at hj
    exact (Nat.lt_irrefl i) hj

theorem block_count_congruent {d n : ℕ} (p : Partition d n) : n ≡ p.val.length [MOD d] := by
  classical
  let block := p.val.get
  have hDisj : ((Finset.univ : Finset (Fin p.val.length)) : Set (Fin p.val.length)).PairwiseDisjoint block := by
    intro i _ j _ hne
    exact Finset.disjoint_left.mpr fun _ hi hj => hne (block_index_unique p hi hj)
  have hUnion : Finset.univ.biUnion block = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨i, hi, _⟩ := p.property.2 x
    exact ⟨i, hi⟩
  have hCard : n = ∑ i, (block i).card := by
    rw [← Finset.card_biUnion hDisj, hUnion, Finset.card_univ, Fintype.card_fin]
  have hMod : (∑ i, (block i).card) ≡ ∑ _i : Fin p.val.length, 1 [MOD d] :=
    Nat.ModEq.sum fun i _ => (p.property.1 _ (List.get_mem _ _)).2
  simpa [← hCard] using hMod

@[simp] theorem prefix_zero {n : ℕ} (blocks : List (Finset (Fin n))) :
    saganSundaram66Prefix blocks 0 = ∅ := rfl

@[simp] theorem prefix_full {d n : ℕ} (p : Partition d n) :
    saganSundaram66Prefix p.val p.val.length = Finset.univ := by
  ext x
  obtain ⟨i, hi, _⟩ := p.property.2 x
  simp only [Finset.mem_univ, iff_true, mem_prefix]
  exact ⟨i, i.isLt, hi⟩

theorem prefix_subset_iff {d n : ℕ} (p : Partition d n) {i j : ℕ}
    (hi : i ≤ p.val.length) (_hj : j ≤ p.val.length) :
    saganSundaram66Prefix p.val i ⊆ saganSundaram66Prefix p.val j ↔ i ≤ j := by
  refine ⟨fun h => ?_, prefix_subset p.val⟩
  by_contra! hji
  exact (not_le_of_gt (show saganSundaram66Prefix p.val j < saganSundaram66Prefix p.val i from
    prefix_strict p hji hi)) h

theorem match_prefix {d n : ℕ} {p q : Partition d n}
    (h : saganSundaram66Refines (some p) (some q)) {i : ℕ} (hi : i ≤ q.val.length) :
    ∃ j ≤ p.val.length, saganSundaram66Prefix p.val j = saganSundaram66Prefix q.val i := by
  by_cases hZero : i = 0
  · subst i
    exact ⟨0, Nat.zero_le _, by simp⟩
  by_cases hLast : i = q.val.length
  · subst i
    exact ⟨p.val.length, le_rfl, by simp⟩
  obtain ⟨j, _, hj, heq⟩ := h i (by omega) (by omega)
  exact ⟨j, hj.le, heq⟩

theorem matched_index_ge {d n : ℕ} {p q : Partition d n}
    (h : saganSundaram66Refines (some p) (some q))
    {i j : ℕ} (hi : i ≤ q.val.length) (hj : j ≤ p.val.length)
    (heq : saganSundaram66Prefix p.val j = saganSundaram66Prefix q.val i) : i ≤ j := by
  induction i generalizing j with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    obtain ⟨k, hk, hkeq⟩ := match_prefix h (show i ≤ q.val.length by omega)
    have hStrict := prefix_strict q (Nat.lt_succ_self i) hi
    rw [← heq, ← hkeq] at hStrict
    have hkj : k < j := by
      by_contra! hle
      exact (not_le_of_gt (show saganSundaram66Prefix p.val k < saganSundaram66Prefix p.val j from
        hStrict)) (prefix_subset p.val hle)
    have := ih (by omega) hk hkeq
    omega

theorem refinement_length {d n : ℕ} {p q : Partition d n}
    (h : saganSundaram66Refines (some p) (some q)) : q.val.length ≤ p.val.length :=
  matched_index_ge h le_rfl le_rfl (by simp)

theorem eq_of_refines_of_length {d n : ℕ} {p q : Partition d n}
    (h : saganSundaram66Refines (some p) (some q)) (hLen : p.val.length = q.val.length) : p = q := by
  have index_eq {i : ℕ} (hi : i ≤ q.val.length) {j : ℕ} (hj : j ≤ p.val.length)
      (hMatch : saganSundaram66Prefix p.val j = saganSundaram66Prefix q.val i) : j = i := by
    refine Nat.le_antisymm ?_ (matched_index_ge h hi hj hMatch)
    induction hAfter : q.val.length - i generalizing i j with
    | zero => omega
    | succ k ih =>
      have hiNext : i + 1 ≤ q.val.length := by omega
      obtain ⟨l, hl, hlEq⟩ := match_prefix h hiNext
      have hStrict := prefix_strict q (Nat.lt_succ_self i) hiNext
      rw [← hlEq, ← hMatch] at hStrict
      have hjl : j < l := by
        by_contra! hle
        exact (not_le_of_gt (show saganSundaram66Prefix p.val j < saganSundaram66Prefix p.val l from
          hStrict)) (prefix_subset p.val hle)
      have := ih hiNext hl hlEq (by omega)
      omega
  have pref {i : ℕ} (hi : i ≤ q.val.length) :
      saganSundaram66Prefix p.val i = saganSundaram66Prefix q.val i := by
    obtain ⟨j, hj, heq⟩ := match_prefix h hi
    rwa [index_eq hi hj heq] at heq
  apply Subtype.ext
  apply List.ext_getElem hLen
  intro i hp hq
  change p.val.get ⟨i, hp⟩ = q.val.get ⟨i, hq⟩
  rw [← prefix_slice p hp, ← prefix_slice q hq, pref (by omega), pref (by omega)]

@[instance_reducible] def partitionOrder (d n : ℕ) : PartialOrder (SaganSundaram66Poset d n) where
  le := saganSundaram66Refines
  lt p q := saganSundaram66Refines p q ∧ ¬ saganSundaram66Refines q p
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl p := by
    cases p with
    | none => trivial
    | some p => exact fun i hi hLast => ⟨i, hi, hLast, rfl⟩
  le_trans p q r hpq hqr := by
    cases p with
    | none => trivial
    | some p =>
      cases q with
      | none => exact False.elim hpq
      | some q =>
        cases r with
        | none => exact False.elim hqr
        | some r =>
          intro i hi hLast
          obtain ⟨j, hj, hjLast, hEq⟩ := hqr i hi hLast
          obtain ⟨k, hk, hkLast, hkEq⟩ := hpq j hj hjLast
          exact ⟨k, hk, hkLast, hkEq.trans hEq⟩
  le_antisymm p q hpq hqp := by
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some q => exact False.elim hqp
    | some p =>
      cases q with
      | none => exact False.elim hpq
      | some q =>
        exact congrArg some (eq_of_refines_of_length hpq
          (Nat.le_antisymm (refinement_length hqp) (refinement_length hpq)))

scoped instance (priority := 2000) refinementOrder (d n : ℕ) :
    PartialOrder (SaganSundaram66Poset d n) := partitionOrder d n

scoped instance (priority := 2000) refinementLE (d n : ℕ) :
    LE (SaganSundaram66Poset d n) := (partitionOrder d n).toLE

scoped instance (priority := 2000) refinementLT (d n : ℕ) :
    LT (SaganSundaram66Poset d n) := (partitionOrder d n).toLT

def blockSpan {d n : ℕ} (p : Partition d n) (a b : ℕ) : Finset (Fin n) :=
  saganSundaram66Prefix p.val b \ saganSundaram66Prefix p.val a

theorem mem_blockSpan {d n a b : ℕ} {p : Partition d n} {x : Fin n} :
    x ∈ blockSpan p a b ↔ ∃ j : Fin p.val.length, a ≤ j.val ∧ j.val < b ∧ x ∈ p.val.get j := by
  simp only [blockSpan, Finset.mem_sdiff, mem_prefix]
  constructor
  · rintro ⟨⟨j, hj, hx⟩, hOutside⟩
    refine ⟨j, ?_, hj, hx⟩
    exact Nat.le_of_not_gt fun hj' => hOutside ⟨j, hj', hx⟩
  · rintro ⟨j, ha, hb, hx⟩
    refine ⟨⟨j, hb, hx⟩, ?_⟩
    rintro ⟨i, hi, hix⟩
    rw [block_index_unique p hix hx] at hi
    exact (Nat.not_lt_of_ge ha) hi

theorem blockSpan_nonempty {d n a b : ℕ} (p : Partition d n) (hab : a < b)
    (hb : b ≤ p.val.length) : (blockSpan p a b).Nonempty := by
  let i : Fin p.val.length := ⟨a, lt_of_lt_of_le hab hb⟩
  obtain ⟨x, hx⟩ := (p.property.1 _ (List.get_mem _ i)).1
  exact ⟨x, mem_blockSpan.mpr ⟨i, le_rfl, hab, hx⟩⟩

theorem blockSpan_card_congruent {d n a b : ℕ} (p : Partition d n) (hb : b ≤ p.val.length) :
    (blockSpan p a b).card ≡ b - a [MOD d] := by
  classical
  let block (i : ℕ) : Finset (Fin n) := p.val[i]?.getD ∅
  have hBlock {i} (hi : i < p.val.length) : block i = p.val.get ⟨i, hi⟩ := by simp [block, hi]
  have hBound {i} (hi : i ∈ Finset.Ico a b) : i < p.val.length :=
    lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hb
  have hDisjoint : ((Finset.Ico a b : Finset ℕ) : Set ℕ).PairwiseDisjoint block := by
    intro i hi j hj hij
    change Disjoint (block i) (block j)
    rw [hBlock (hBound hi), hBlock (hBound hj)]
    exact Finset.disjoint_left.mpr fun _ hx hy => hij (Fin.val_eq_of_eq (block_index_unique p hx hy))
  have hUnion : blockSpan p a b = (Finset.Ico a b).biUnion block := by
    ext x
    simp only [mem_blockSpan, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hj, hx⟩
      exact ⟨i, Finset.mem_Ico.mpr ⟨hi, hj⟩, hBlock i.isLt ▸ hx⟩
    · rintro ⟨i, hi, hx⟩
      obtain ⟨ha, hb'⟩ := Finset.mem_Ico.mp hi
      exact ⟨⟨i, hBound hi⟩, ha, hb', hBlock (hBound hi) ▸ hx⟩
  rw [hUnion, Finset.card_biUnion hDisjoint]
  have hMod : (∑ i ∈ Finset.Ico a b, (block i).card) ≡ (∑ _i ∈ Finset.Ico a b, 1) [MOD d] := by
    apply Nat.ModEq.sum
    intro i hi
    rw [hBlock (hBound hi)]
    exact (p.property.1 _ (List.get_mem _ _)).2
  simpa using hMod

end SaganSundaram
