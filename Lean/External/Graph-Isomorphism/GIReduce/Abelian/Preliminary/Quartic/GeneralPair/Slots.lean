module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Chart
public import GIReduce.Abelian.Preliminary.Quartic.Paired.Layout
public import Mathlib.Logic.Equiv.Option

@[expose] public section

/-!
# Two copies of a slot action with a shared top slot

The distinguished point of the old slot action is fixed. Removing
it, doubling the permutation and putting one fixed point back gives
a slot action on the disjoint union of the row indices.
-/

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Faithful Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (C : Cover.Chart H Q I n) (π : G →* Q)

variable (L : C.Layout)

theorem row_apply (x : H) (i : I) :
    (L.slots x) (some i) = some (Equiv.removeNone (L.slots x) i) := by
  apply (Equiv.removeNone_some (L.slots x) _).symm
  cases he : (L.slots x) (some i) with
  | some j => exact ⟨j,rfl⟩
  | none => exact False.elim (Option.some_ne_none _ ((L.slots x).injective
      (he.trans (L.fixed x).symm)))

def rowAction : H →* Equiv.Perm I where
  toFun x := Equiv.removeNone (L.slots x)
  map_one' := by
    apply Equiv.ext
    intro i
    apply Option.some.inj
    rw [← row_apply,map_one]
    rfl
  map_mul' x y := by
    apply Equiv.ext
    intro i
    apply Option.some.inj
    rw [← row_apply,map_mul,Equiv.Perm.mul_apply,row_apply C L y,row_apply C L x]
    rfl

def slots : H →* Equiv.Perm (Option (I ⊕ I)) where
  toFun x := Equiv.optionCongr (Equiv.sumCongr (rowAction C L x) (rowAction C L x))
  map_one' := by
    rw [map_one]
    apply Equiv.ext
    rintro (_|i)
    · rfl
    cases i <;> rfl
  map_mul' x y := by
    rw [map_mul]
    apply Equiv.ext
    rintro (_|i)
    · rfl
    cases i <;> rfl

theorem slots_left (x : H) (i : Option I) :
    slots C L x (i.map Sum.inl) = (L.slots x i).map Sum.inl := by
  cases i with
  | none => rw [L.fixed]; rfl
  | some i => rw [row_apply]; rfl

theorem slots_right (x : H) (i : Option I) :
    slots C L x (i.map Sum.inr) = (L.slots x i).map Sum.inr := by
  cases i with
  | none => rw [L.fixed]; rfl
  | some i => rw [row_apply]; rfl

theorem slots_trivial : C.top.ker ≤ (slots C L).ker := by
  intro x hx
  have he := MonoidHom.mem_ker.mp (L.trivial hx)
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  rintro (_|i)
  · rfl
  cases i with
  | inl i => exact (slots_left C L x (some i)).trans (by rw [he]; rfl)
  | inr i => exact (slots_right C L x (some i)).trans (by rw [he]; rfl)

end GI.Abelian.Preliminary.GeneralPair
