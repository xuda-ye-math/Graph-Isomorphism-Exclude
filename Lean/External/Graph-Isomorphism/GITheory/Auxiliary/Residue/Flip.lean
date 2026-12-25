module

public import GITheory.Auxiliary.Residue.History
public import GITheory.Auxiliary.Common.Stop

@[expose] public section

/-!
# Reading a complete section on the second side
-/

noncomputable section

namespace GI.Auxiliary.Common.Regular

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Projection GI.Auxiliary.Residue

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {M : Type*} [Ring M] [Algebra F M] {R : Regular F V M}
variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

open scoped GI.Auxiliary.Common.Regular

namespace Supports.Section

variable [Finite M] {C : Subalgebra F M}
    (L : Section (R := R.flip) (A := B) C.op) (s : R.flip.Supports B)

def otherSide : Family F H C :=
  ((L.family s).map C.mopAlgEquivOp.symm.toAlgHom).reverse

theorem second_span (h : s.span C.op = C.op) :
    Spanning (L.otherSide s).coeff :=
  ((s.spanning _ h).image C.mopAlgEquivOp.symm.toAlgHom
    C.mopAlgEquivOp.symm.surjective).unop

theorem second_iff [Module.Finite F R.flip.D] (g : H) (q : Cˣ) :
    (L.otherSide s).allows g q ↔ R.flip.Label B g (turn (inside C q⁻¹)) := by
  let w := Units.map C.mopAlgEquivOp.toAlgHom.toMonoidHom (turn q⁻¹)
  change _ ↔ R.flip.Label B g (inside C.op w)
  rw [otherSide,Family.reverse_iff,← L.family_iff s]
  let v := (w * (L.choose g)⁻¹).val
  change C.mopAlgEquivOp.symm v ∈ (R.flip.kernelAt B C.op).map
    C.mopAlgEquivOp.symm.toAlgHom ↔ v ∈ _
  constructor
  · rintro ⟨a,ha,he⟩
    exact C.mopAlgEquivOp.symm.injective he ▸ ha
  · exact fun h => ⟨_,h,rfl⟩

end Supports.Section

end GI.Auxiliary.Common.Regular
