module

public import GITheory.Auxiliary.Residue.Center
public import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

/-!
# The commutant of right multiplication

We identify the commutant in the ambient endomorphism algebra
with an endomorphism ring over the opposite subalgebra. This
also proves semisimplicity of the commutant for a finite module.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Commutant

open Module MulOpposite

variable {F M : Type*} [Field F] [Ring M] [Algebra F M] (C : Subalgebra F M)

def algebra : Subalgebra F (End F M) :=
  Subalgebra.centralizer F (Set.range fun c : C => LinearMap.mulRight F c.val)

theorem criterion {f : End F M} :
    f ∈ algebra C ↔ ∀ x c, c ∈ C → f (x*c) = f x*c := by
  rw [algebra,Subalgebra.mem_centralizer_iff]
  constructor
  · intro h x c hc
    exact (LinearMap.congr_fun (h _ (Set.mem_range_self (⟨c,hc⟩ : C))) x).symm
  · rintro h _ ⟨c,rfl⟩
    exact LinearMap.ext fun x => (h x c.val c.property).symm

theorem contains (x : M) : LinearMap.mulLeft F x ∈ algebra C :=
  (criterion C).mpr fun y z _ => (mul_assoc x y z).symm

scoped instance rightModule : Module Cᵐᵒᵖ M := Module.compHom M (RingHom.op C.val.toRingHom)

scoped instance tower : IsScalarTower F Cᵐᵒᵖ M :=
  ⟨fun a c x => mul_smul_comm a x c.unop.val⟩

theorem right (c : C) (x : M) : op c • x = x*c.val := rfl

def inclusion (f : End Cᵐᵒᵖ M) : algebra C :=
  ⟨f.restrictScalars F,(criterion C).mpr fun x c hc => f.map_smul (op (⟨c,hc⟩ : C)) x⟩

def recover (f : algebra C) : End Cᵐᵒᵖ M where
  toFun := f.val
  map_add' := map_add f.val
  map_smul' c x := (criterion C).mp f.property x _ c.unop.property

def equivalence : End Cᵐᵒᵖ M ≃+* algebra C where
  toFun := inclusion C
  invFun := recover C
  left_inv _ := LinearMap.ext fun _ => rfl
  right_inv _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)

theorem semisimple [Finite M] [IsSemisimpleRing C] : IsSemisimpleRing (algebra C) := by
  have := IsSemisimpleRing.moduleEnd Cᵐᵒᵖ M
  exact (equivalence C).isSemisimpleRing

end GI.Auxiliary.Residue.Commutant
