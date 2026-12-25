module

public import GITheory.Position.Batches.PullExtra

@[expose] public section

/-!
# Recombining the independent tests on a cyclic span

A saved test returns the complement elements for which the batch lift
can be followed by a test unit. Commutation lets us put the complement
last. For fixed batch and complement elements the unit is unique, since
the two products are centralizing maps agreeing on a cyclic vector.
Agreement of the inverses follows from uniqueness of the ambient unit.
The argument works for any nonempty family of test subgroups.
-/

namespace GI.Position.Batches

open Module

variable {F Z : Type*} [Field F] [Ring Z] [Algebra F Z]
    {R T : Subalgebra F Z}

def forgetUnit (a : Rˣ) : Zˣ := Units.map R.val.toMonoidHom a

def includeUnit (h : R ≤ T) (a : Rˣ) : Tˣ :=
  Units.map (Subalgebra.inclusion h).toMonoidHom a

def localUnit (a : Zˣ) (ha : a.val ∈ R) (hi : (↑a⁻¹ : Z) ∈ R) : Rˣ :=
  ⟨⟨_,ha⟩,⟨_,hi⟩,Subtype.ext a.mul_inv,Subtype.ext a.inv_mul⟩

namespace Context.Corrections

variable {H V C : Type*} [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {U : Submodule F V} {M Y : Subgroup H}
  (E : D.Corrections M U) (x y : U) (g : D.batchGroup M U) (v : H)

def passes (R : Subalgebra F (RowEnd F U)) : Prop :=
  ∃ a : Rˣ, D.action.act v (((E.lift g).val * a.val.val).unop x).val = y.val

theorem witness_unique (hu : U = D.orbitSpan Y x.val) (hc : D.Commutes Y M)
    {a b : (RowEnd F U)ˣ} (ha : a.val ∈ D.central Y U) (hb : b.val ∈ D.central Y U)
    (h : D.action.act v (((E.lift g).val * a.val).unop x).val =
      D.action.act v (((E.lift g).val * b.val).unop x).val) : a = b := by
  have hm : (E.lift g).val ∈ D.central Y U :=
    D.restricted_central Y U hc g.property.1 (E.carries g)
  apply Units.ext
  apply (E.lift g).mul_right_inj.mp
  exact D.central_ext Y U x hu ((D.central Y U).mul_mem hm ha)
    ((D.central Y U).mul_mem hm hb) (Subtype.ext ((D.action.act v).injective h))

theorem recombine (hu : U = D.orbitSpan Y x.val) (hc : D.Commutes Y M)
    (tests : Set (Subgroup (D.batchGroup M U))) (hne : tests.Nonempty)
    (R : Subalgebra F (RowEnd F U))
    (hr : ∀ a, a ∈ R ↔ ∀ L ∈ tests, a ∈ E.testAlgebra L) :
    E.passes x y g v R ↔ ∀ L ∈ tests, E.passes x y g v (E.testAlgebra L) := by
  constructor
  · rintro ⟨a,ha⟩ L hl
    have h : R ≤ E.testAlgebra L := fun _ hx => (hr _).mp hx L hl
    exact ⟨includeUnit h a,ha⟩
  · intro h
    obtain ⟨L₀,h₀⟩ := hne
    obtain ⟨a,ha⟩ := h L₀ h₀
    have hmem (L) (hl : L ∈ tests) :
        (forgetUnit a).val ∈ E.testAlgebra L ∧
        (↑(forgetUnit a)⁻¹ : RowEnd F U) ∈ E.testAlgebra L := by
      obtain ⟨b,hb⟩ := h L hl
      have he : forgetUnit a = forgetUnit b := E.witness_unique x g v hu hc
        (E.test_central Y _ hc a.val.property) (E.test_central Y _ hc b.val.property)
        (ha.trans hb.symm)
      rw [he]
      exact ⟨b.val.property,(↑b⁻¹ : E.testAlgebra L).property⟩
    exact ⟨localUnit (forgetUnit a) ((hr _).mpr fun L hL => (hmem L hL).1)
      ((hr _).mpr fun L hL => (hmem L hL).2),ha⟩

end Context.Corrections
end GI.Position.Batches
