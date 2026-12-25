module

public import GITheory.Table.Fixed.Alternating.Extract
public import GITheory.Group.Simple.Orbits

@[expose] public section

/-!
# Maximal subgroups preserving nontrivial partitions

The full alternating group cannot preserve a nontrivial proper
partition. Consequently a maximal subgroup preserving such a partition
contains the whole alternating group on each cell.
-/

namespace GI.Tables.Fixed.Recognition.Partition

open GI.Alternating Equiv

variable {X : Type} [Fintype X] [DecidableEq X] (r : Setoid X)

open scoped Classical in
noncomputable def cell (x : X) := Finset.univ.filter fun y => r x y

omit [DecidableEq X] in
theorem mem (x y : X) : y ∈ cell r x ↔ r x y := by
  classical
  rw [cell,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

omit [DecidableEq X] in
theorem proper (ht : r ≠ ⊤) (x : X) : (cell r x).card < Fintype.card X := by
  have he : ∃ y, ¬ r x y := by
    by_contra! hn
    exact ht (Setoid.eq_top_iff.mpr fun a b => r.trans (r.symm (hn a)) (hn b))
  obtain ⟨y,hy⟩ := he
  exact Finset.card_lt_univ_of_notMem (show y ∉ cell r x from mt (mem r x y).mp hy)

omit [DecidableEq X] in
theorem separated (x y : X) : cell r x = cell r y ∨ Disjoint (cell r x) (cell r y) := by
  by_cases h : r x y
  · left
    ext z
    rw [mem,mem]
    exact ⟨r.trans (r.symm h),r.trans h⟩
  right
  exact Finset.disjoint_left.mpr fun z hx hy =>
    h (r.trans ((mem r x z).mp hx) (r.symm ((mem r y z).mp hy)))

def preserving : Subgroup (alternatingGroup X) where
  carrier := {g | ∀ x y, r x y ↔ r (g.val x) (g.val y)}
  one_mem' _ _ := Iff.rfl
  mul_mem' {g h} hg hh x y := (hh x y).trans (hg _ _)
  inv_mem' {g} hg x y := by
    change r x y ↔ r (g.val.symm x) (g.val.symm y)
    simpa using (hg (g.val.symm x) (g.val.symm y)).symm

theorem translates {g : alternatingGroup X} (hg : g ∈ preserving r) (x : X) :
    (cell r x).map g.val.toEmbedding = cell r (g.val x) := by
  ext y
  rw [Finset.mem_map_equiv,mem,mem]
  simpa using hg x (g.val.symm y)

theorem supported (x : X) : onLetters (cell r x) ≤ preserving r := by
  intro g hg
  have he (y : X) : r y (g.val y) := by
    by_cases hm : y ∈ g.val.support
    · have hs := mem_onLetters.mp hg
      exact r.trans (r.symm ((mem _ _ _).mp (hs hm)))
        ((mem _ _ _).mp (hs (Perm.apply_mem_support.mpr hm)))
    rw [Perm.notMem_support.mp hm]
  exact fun y z => ⟨fun h => r.trans (r.symm (he y)) (r.trans h (he z)),
    fun h => r.trans (he y) (r.trans h (r.symm (he z)))⟩

omit [Fintype X] [DecidableEq X] in
theorem exists_pair (hb : r ≠ ⊥) : ∃ x y, r x y ∧ x ≠ y := by
  by_contra! h
  exact hb (bot_unique (fun _ _ hx => h _ _ hx))

theorem missing (hv : 5 ≤ Fintype.card X) (hb : r ≠ ⊥) (ht : r ≠ ⊤) :
    preserving r ≠ ⊤ := by
  intro h
  obtain ⟨x,y,hxy,hne⟩ := exists_pair r hb
  have he : ∃ z, ¬ r x z := by
    by_contra! hn
    exact ht (Setoid.eq_top_iff.mpr fun a b => r.trans (r.symm (hn a)) (hn b))
  obtain ⟨z,hz⟩ := he
  have hl : ({x,y,z} : Finset X).card < (Finset.univ : Finset X).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_le_three (by omega)
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
  have hx : x ≠ z := fun h => hz (h ▸ r.refl x)
  have hy : y ≠ z := fun h => hz (h ▸ hxy)
  let p := swap y z * swap z w
  have hp : p.IsThreeCycle := card_support_eq_three_iff.mp (by
    rw [show p = _ from rfl,Perm.support_swap_mul_swap (by simp [hy,Ne.symm hw.2.1,Ne.symm hw.2.2])]
    simp [hy,Ne.symm hw.2.1,Ne.symm hw.2.2])
  let g : alternatingGroup X := ⟨p,hp.mem_alternatingGroup⟩
  have hg : g ∈ preserving r := h.symm ▸ Subgroup.mem_top _
  have he' : r (p x) (p y) := (hg x y).mp hxy
  have hwx := Ne.symm hw.1
  have hwy := Ne.symm hw.2.1
  apply hz
  simpa only [p,Perm.mul_apply,swap_apply_of_ne_of_ne hx hwx,swap_apply_of_ne_of_ne hne hx,
    swap_apply_of_ne_of_ne hy hwy,swap_apply_left] using he'

abbrev action (L : Subgroup (alternatingGroup X)) :=
  RightAction.ofPerm ((alternatingGroup X).subtype.comp L.subtype)

variable {r} {L : Subgroup (alternatingGroup X)}

theorem contained (hr : (action L).Invariant r) : L ≤ preserving r := by
  intro g hg x y
  let k : L := ⟨g,hg⟩
  constructor
  · intro h
    have he := hr h k⁻¹
    simpa only [action,RightAction.ofPerm_act,map_inv,inv_inv,MonoidHom.comp_apply,Subgroup.coe_subtype,k] using he
  · intro h
    have he : r (g.val.symm (g.val x)) (g.val.symm (g.val y)) := hr h k
    simpa using he

theorem maximal (hv : 5 ≤ Fintype.card X) (hm : IsCoatom L)
    (hr : (action L).Invariant r) (hb : r ≠ ⊥) (ht : r ≠ ⊤) :
    L = preserving r :=
  (contained hr).eq_or_lt.resolve_right fun hl => missing r hv hb ht (hm.2 _ hl)

end GI.Tables.Fixed.Recognition.Partition
