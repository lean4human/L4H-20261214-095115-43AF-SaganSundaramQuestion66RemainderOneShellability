import SaganShellability.WindowMerges

namespace SaganSundaram

def oneBlock {d n : ℕ} (hn : 0 < n) (hMod : n ≡ 1 [MOD d]) : Partition d n := by
  refine ⟨[Finset.univ], ?_, ?_⟩
  · intro block hb
    obtain rfl : block = Finset.univ := by simpa using hb
    exact ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩, by simpa [Nat.ModEq] using hMod⟩
  · intro x
    refine ⟨0, Finset.mem_univ _, ?_⟩
    intro i _
    apply Fin.ext
    have h := i.isLt
    change i.val < 1 at h
    change i.val = 0
    omega

theorem all_refine_oneBlock {d n : ℕ} (hn : 0 < n) (hMod : n ≡ 1 [MOD d])
    (p : SaganSundaram66Poset d n) : p ≤ some (oneBlock hn hMod) := by
  cases p with
  | none => trivial
  | some p =>
    intro i hi hEnd
    change i < 1 at hEnd
    omega

theorem length_pos {d n : ℕ} (p : Partition d n) (hn : 0 < n) : 0 < p.val.length := by
  obtain ⟨i, _, _⟩ := p.property.2 ⟨0, hn⟩
  exact Nat.zero_lt_of_lt i.isLt

theorem partition_card_sum {d n : ℕ} (p : Partition d n) : ∑ i : Fin p.val.length, (p.val.get i).card = n := by
  have hPair : ((Finset.univ : Finset (Fin p.val.length)) : Set _).PairwiseDisjoint p.val.get := by
    intro i _ j _ hne
    exact Finset.disjoint_left.mpr fun _ hi hj => hne (block_index_unique p hi hj)
  have hUnion : Finset.univ.biUnion p.val.get = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, iff_true]
    obtain ⟨i, hi, _⟩ := p.property.2 x
    exact ⟨i, hi⟩
  rw [← Finset.card_biUnion hPair, hUnion, Finset.card_univ, Fintype.card_fin]

theorem length_le_labels {d n : ℕ} (p : Partition d n) : p.val.length ≤ n := by
  calc
    p.val.length = ∑ _i : Fin p.val.length, 1 := by simp
    _ ≤ ∑ i : Fin p.val.length, (p.val.get i).card :=
      Finset.sum_le_sum fun i _ => (Finset.Nonempty.card_pos (p.property.1 _ (List.get_mem _ i)).1)
    _ = n := partition_card_sum p

def blocksOfWord {n : ℕ} (word : List (Fin n)) : List (Finset (Fin n)) := word.map fun x => {x}

theorem get_blocksOfWord {n : ℕ} (word : List (Fin n)) (i : Fin (blocksOfWord word).length) :
    (blocksOfWord word).get i = {word.get ⟨i.val, by simpa [blocksOfWord] using i.isLt⟩} := by
  change (word.map fun x => ({x} : Finset (Fin n)))[i.val] = _
  rw [List.getElem_map]
  rfl

def ofWord {n d : ℕ} (word : List (Fin n)) (nodup : word.Nodup) (complete : ∀ x, x ∈ word) : Partition d n := by
  refine ⟨blocksOfWord word, ?_, ?_⟩
  · intro b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    simp
  · intro x
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (complete x)
    let i' : Fin (blocksOfWord word).length := ⟨i.val, by simp [blocksOfWord]⟩
    refine ⟨i', ?_, ?_⟩
    · change x ∈ (blocksOfWord word).get i'
      rw [get_blocksOfWord, Finset.mem_singleton]
      exact hi.symm
    · intro j hj
      change x ∈ (blocksOfWord word).get j at hj
      simp only [get_blocksOfWord, Finset.mem_singleton] at hj
      have h := nodup.get_inj_iff.mp (hj.symm.trans hi.symm)
      exact Fin.ext (congrArg (fun k : Fin word.length => k.val) h)

theorem prefix_blocksOfWord {n : ℕ} (word : List (Fin n)) (i : ℕ) :
    saganSundaram66Prefix (blocksOfWord word) i = (word.take i).toFinset := by
  induction word generalizing i with
  | nil => simp [saganSundaram66Prefix, blocksOfWord]
  | cons x word ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [saganSundaram66Prefix, blocksOfWord, List.map_cons, List.take_succ_cons,
        List.foldr_cons, List.toFinset_cons]
      change ({x} : Finset (Fin n)) ∪ saganSundaram66Prefix (blocksOfWord word) i = _
      rw [ih, Finset.singleton_union]

def listLabels {n : ℕ} (blocks : List (Finset (Fin n))) : List (Fin n) :=
  blocks.flatMap Finset.sort

theorem mem_listLabels {n : ℕ} {blocks : List (Finset (Fin n))} {x : Fin n} :
    x ∈ listLabels blocks ↔ ∃ block ∈ blocks, x ∈ block := by
  simp [listLabels, List.mem_flatMap, Finset.mem_sort]

theorem listLabels_pairwise {d n : ℕ} (p : Partition d n) : (listLabels p.val).Nodup := by
  rw [listLabels, List.nodup_flatMap]
  refine ⟨fun b _ => b.sort_nodup _, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  change List.Disjoint (p.val[i]'hi).sort (p.val[j]'hj).sort
  intro x hx hy
  have h := block_index_unique p (Finset.mem_sort _ |>.mp hx) (Finset.mem_sort _ |>.mp hy)
  exact (Nat.ne_of_lt hij) (congrArg Fin.val h)

theorem listLabels_complete {d n : ℕ} (p : Partition d n) (x : Fin n) : x ∈ listLabels p.val := by
  obtain ⟨i, hi, _⟩ := p.property.2 x
  exact mem_listLabels.mpr ⟨_, List.get_mem _ i, hi⟩

theorem word_length {n : ℕ} {word : List (Fin n)} (hNodup : word.Nodup) (hAll : ∀ x, x ∈ word) :
    word.length = n := by
  have hFinset : word.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using hAll)
  rw [← List.toFinset_card_of_nodup hNodup, hFinset, Finset.card_univ, Fintype.card_fin]

def singletonRefinement {d n : ℕ} (p : Partition d n) : Partition d n :=
  ofWord (listLabels p.val) (listLabels_pairwise p) (listLabels_complete p)

theorem singletonRefinement_length {d n : ℕ} (p : Partition d n) : (singletonRefinement p).val.length = n := by
  change (blocksOfWord (listLabels p.val)).length = n
  simp [blocksOfWord, word_length (listLabels_pairwise p) (listLabels_complete p)]

theorem singletonRefinement_refines {d n : ℕ} (p : Partition d n) :
    saganSundaram66Refines (some (singletonRefinement p)) (some p) := by
  intro i hi hEnd
  let early := listLabels (p.val.take i)
  let late := listLabels (p.val.drop i)
  let full := listLabels p.val
  have hAppend : early ++ late = full := by
    simp only [early, late, full, listLabels, ← List.flatMap_append, List.take_append_drop]
  have hPrefix : saganSundaram66Prefix (singletonRefinement p).val early.length =
      saganSundaram66Prefix p.val i := by
    change saganSundaram66Prefix (blocksOfWord full) early.length = _
    rw [prefix_blocksOfWord, ← hAppend, List.take_left]
    ext x
    simp only [saganSundaram66Prefix]
    change x ∈ early.toFinset ↔ x ∈ (p.val.take i).foldr (· ∪ ·) ∅
    rw [List.mem_toFinset, mem_listLabels]
    induction p.val.take i with
    | nil => simp
    | cons b bs ih => simp [exists_or, or_and_right, ← ih]
  refine ⟨early.length, ?_, ?_, hPrefix⟩
  · by_contra! hNo
    have hh := prefix_strict p hi hEnd.le
    rw [← hPrefix, Nat.eq_zero_of_le_zero hNo, prefix_zero] at hh
    exact (lt_irrefl _) hh
  · have hLe : early.length ≤ (singletonRefinement p).val.length := by
      change early.length ≤ (blocksOfWord full).length
      simp [blocksOfWord, ← hAppend]
    refine lt_of_le_of_ne hLe ?_
    intro hEq
    have hStrict := prefix_strict p hEnd le_rfl
    rw [← hPrefix, hEq, prefix_full, prefix_full] at hStrict
    exact (lt_irrefl _) hStrict

theorem cover_bottom_iff_length {d n : ℕ} {p : Partition d n} :
    (none : SaganSundaram66Poset d n) ⋖ some p ↔ p.val.length = n := by
  constructor
  · intro h
    have hBot : (none : SaganSundaram66Poset d n) ≤ some (singletonRefinement p) := trivial
    rcases h.eq_or_eq hBot (singletonRefinement_refines p) with hEq | hEq
    · cases hEq
    · have hp := Option.some.inj hEq
      rw [← hp, singletonRefinement_length]
  · intro hLen
    have hBot : (none : SaganSundaram66Poset d n) ≤ some p := trivial
    refine ⟨lt_of_le_of_ne hBot (by simp), ?_⟩
    intro q hq hqp
    cases q with
    | none => exact hq.false
    | some q =>
      have hDrop := less_length_of_refinement hqp
      have hBound := length_le_labels q
      omega

end SaganSundaram
