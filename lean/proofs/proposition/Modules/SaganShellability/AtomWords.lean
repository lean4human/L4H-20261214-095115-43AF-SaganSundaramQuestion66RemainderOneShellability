import SaganShellability.SingletonPartitions

namespace SaganSundaram

theorem atom_card_one {d n : ℕ} (p : Partition d n) (hLen : p.val.length = n)
    (i : Fin p.val.length) : (p.val.get i).card = 1 := by
  have hp (j : Fin p.val.length) : 1 ≤ (p.val.get j).card :=
    Finset.Nonempty.card_pos (p.property.1 _ (List.get_mem _ j)).1
  apply Nat.le_antisymm _ (hp i)
  by_contra! hLt
  have hSum : (∑ _j : Fin p.val.length, 1) < ∑ j : Fin p.val.length, (p.val.get j).card :=
    Finset.sum_lt_sum (fun j _ => hp j) ⟨i, Finset.mem_univ _, hLt⟩
  rw [partition_card_sum] at hSum
  simp [hLen] at hSum

noncomputable def atomLabel {d n : ℕ} (p : Partition d n) (hLen : p.val.length = n)
    (i : Fin n) : Fin n :=
  Classical.choose (Finset.card_eq_one.mp (atom_card_one p hLen (Fin.cast hLen.symm i)))

theorem atomLabel_singleton {d n : ℕ} (p : Partition d n) (hLen : p.val.length = n)
    (i : Fin n) : p.val.get (Fin.cast hLen.symm i) = {atomLabel p hLen i} :=
  Classical.choose_spec (Finset.card_eq_one.mp (atom_card_one p hLen (Fin.cast hLen.symm i)))

theorem atomLabel_bijective {d n : ℕ} (p : Partition d n) (hLen : p.val.length = n) :
    Function.Bijective (atomLabel p hLen) := by
  constructor
  · intro i j hEq
    have hi : atomLabel p hLen i ∈ p.val.get (Fin.cast hLen.symm i) := by
      rw [atomLabel_singleton p hLen i]
      simp
    have hj : atomLabel p hLen i ∈ p.val.get (Fin.cast hLen.symm j) := by
      rw [atomLabel_singleton p hLen j, hEq]
      simp
    exact (Fin.cast_inj _).mp (block_index_unique p hi hj)
  · intro x
    obtain ⟨i, hi, _⟩ := p.property.2 x
    let j := Fin.cast hLen i
    have he := atomLabel_singleton p hLen j
    have eq : Fin.cast hLen.symm j = i := by rfl
    rw [eq] at he
    rw [he, Finset.mem_singleton] at hi
    exact ⟨j, hi.symm⟩

theorem atomPrefix_mem {d n : ℕ} (p : Partition d n) (hLen : p.val.length = n)
    {i : ℕ} {x : Fin n} :
    x ∈ saganSundaram66Prefix p.val i ↔ ∃ j : Fin n, j.val < i ∧ atomLabel p hLen j = x := by
  rw [mem_prefix]
  constructor
  · rintro ⟨j, hj, hx⟩
    let k := Fin.cast hLen j
    have hEq : j = Fin.cast hLen.symm k := rfl
    rw [hEq, atomLabel_singleton p hLen k, Finset.mem_singleton] at hx
    exact ⟨k, hj, hx.symm⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨Fin.cast hLen.symm j, hj, ?_⟩
    rw [atomLabel_singleton p hLen j]
    simp

theorem perm_word_nodup {n : ℕ} (e : Equiv.Perm (Fin n)) : (List.ofFn e).Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro i j eq
  change (List.ofFn e)[i.val] = (List.ofFn e)[j.val] at eq
  rw [List.getElem_ofFn, List.getElem_ofFn] at eq
  exact Fin.ext (congrArg (fun k : Fin n => k.val) (e.injective eq))

def atomOfPerm {d n : ℕ} (e : Equiv.Perm (Fin n)) : Partition d n :=
  ofWord (List.ofFn e) (perm_word_nodup e) (fun x => List.mem_ofFn.mpr ⟨e.symm x, e.apply_symm_apply x⟩)

@[simp] theorem atomOfPerm_length {d n : ℕ} (e : Equiv.Perm (Fin n)) :
    (atomOfPerm (d := d) e).val.length = n := by
  change (blocksOfWord (List.ofFn e)).length = n
  simp [blocksOfWord]

theorem atomOfPerm_label {d n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    atomLabel (atomOfPerm (d := d) e) (atomOfPerm_length e) i = e i := by
  have hSingleton := atomLabel_singleton (atomOfPerm (d := d) e) (atomOfPerm_length e) i
  let j : Fin (blocksOfWord (List.ofFn e)).length := ⟨i.val, by simp [blocksOfWord]⟩
  change (blocksOfWord (List.ofFn e)).get j = _ at hSingleton
  rw [get_blocksOfWord (List.ofFn e) j] at hSingleton
  have hGet : ((List.ofFn e)[i.val]) = e i := by simp
  have hEq : ({e i} : Finset (Fin n)) = {atomLabel (atomOfPerm (d := d) e) (atomOfPerm_length e) i} := by
    simpa only [List.get_eq_getElem, j, hGet] using hSingleton
  exact (Finset.singleton_inj.mp hEq).symm

theorem prefix_card_atom {d n : ℕ} (p : Partition d n) (hLen : p.val.length = n)
    {i : ℕ} (hi : i ≤ n) : (saganSundaram66Prefix p.val i).card = i := by
  classical
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective _ (atomLabel_bijective p hLen)
  have hPrefix : saganSundaram66Prefix p.val i = ((List.ofFn e).take i).toFinset := by
    ext x
    rw [List.mem_toFinset, atomPrefix_mem p hLen]
    constructor
    · rintro ⟨j, hj, hx⟩
      refine List.mem_iff_getElem.mpr ⟨j.val, by simp [hj, j.isLt], ?_⟩
      simpa [e] using hx
    · intro hx
      obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hx
      have hBoth : j < i ∧ j < n := by simpa using hj
      refine ⟨⟨j, hBoth.2⟩, hBoth.1, ?_⟩
      simpa [e] using eq
  rw [hPrefix, List.toFinset_card_of_nodup (perm_word_nodup e).take, List.length_take, List.length_ofFn, min_eq_left hi]

end SaganSundaram
