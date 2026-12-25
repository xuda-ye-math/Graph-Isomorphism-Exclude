module

public import GITheory.Auxiliary.Radical.Normalize
public import GITheory.Position.Algebra.Central
public import Mathlib.RingTheory.SimpleRing.Field

@[expose] public section

/-!
# Centralizing a system over one simple coefficient algebra

The allowed units form a genuine group over the labels. A simple
coefficient algebra has no nontrivial central idempotents, so the
commutator lifting theorem supplies a centralizing unit above every
label of the perfect group.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Rectangle

open GI.FiniteAlgebra GI.Position GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Residue Module MulOpposite

theorem fixes {R : Type*} [Ring R] [IsSimpleRing R] (e : R ≃+* R) :
    FixesLabels e := by
  classical
  intro b hb hc
  let : Field (Subring.center R) := (IsSimpleRing.isField_center R).toField
  let a : Subring.center R := ⟨b,Subring.mem_center_iff.mpr fun x => (hc x).symm⟩
  have ha : a * a = a := Subtype.ext hb.eq
  by_cases h : a = 0
  · rw [show b = 0 from congrArg Subtype.val h,map_zero]
  have h1 : a = 1 := mul_left_cancel₀ h (ha.trans (mul_one a).symm)
  rw [show b = 1 from congrArg Subtype.val h1,map_one]

variable {F G M : Type*} [Field F] [Group G] [Ring M] [Algebra F M]
    [Finite M] (E : Family F G M)

def group : Subgroup (G × Mˣ) where
  carrier := {z | E.allows z.1 z.2}
  one_mem' := E.identity
  mul_mem' := fun h k => E.times h k
  inv_mem' := fun h => E.inverse h

def cover : LiftCover (group E) G M where
  q := (MonoidHom.fst G Mˣ).comp (group E).subtype
  onto g := ⟨⟨(g,E.lift g),E.base g⟩,rfl⟩
  act := (Units.coeHom M).comp ((MonoidHom.snd G Mˣ).comp (group E).subtype)
  B := E.coeff.toSubring
  normalizes g b := (E.normalizes g.property).forward _ b.property
  kernel g hg := by
    have h : E.allows g.val.1 g.val.2 := g.property
    rw [show g.val.1 = 1 from hg,E.one_iff] at h
    exact h
  realizes u := by
    let v := Units.map E.coeff.toSubring.subtype.toMonoidHom u
    exact ⟨⟨(1,v),(E.one_iff v).mpr u.val.property⟩,rfl,rfl⟩

theorem central [IsSimpleRing E.coeff] [Group.IsPerfect G] (g : G) :
    ∃ p : Mˣ, E.allows g p ∧ ∀ a ∈ E.coeff, Commute p.val a := by
  let D := cover E
  let : IsSimpleRing D.B := inferInstanceAs (IsSimpleRing E.coeff)
  let : IsSemisimpleRing D.B :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr isArtinian_of_finite
  have he := D.center_onto (K := ⊤) (fun z _ => fixes (D.auto z))
  obtain ⟨z,hz,rfl⟩ := (he.ge (Subgroup.mem_top g) :
    g ∈ (D.centerOver ⊤).map D.q)
  exact ⟨z.val.2,z.property,fun _ h => D.center_commutes hz h⟩

end GI.Auxiliary.SingleExponential.Rectangle
