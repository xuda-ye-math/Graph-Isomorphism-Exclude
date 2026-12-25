module

public import GIReduce.LogSquared.Positions.TreeCutCorner

@[expose] public section

/-!
# Change basis so the ideal has only leading output coordinates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
variable (U D : Submodule E V) (h : IsCompl U D)

theorem split_zero (v : V) :
    ((U.prodEquivOfIsCompl D h).symm v).2 = 0 ↔ v ∈ U := by
  let f := U.prodEquivOfIsCompl D h
  change (f.symm v).2 = 0 ↔ _
  constructor
  · intro he
    have eq : v = (f.symm v).1.val := by
      calc
        _ = f (f.symm v) := (f.apply_symm_apply _).symm
        _ = (f.symm v).1.val + (f.symm v).2.val := rfl
        _ = _ := by rw [he,Submodule.coe_zero,add_zero]
    exact eq.symm ▸ (f.symm v).1.property
  intro hv
  have he : f (⟨v,hv⟩,0) = v := add_zero v
  exact congrArg Prod.snd (f.symm_apply_eq.mpr he.symm)

def cornerChange : (End E V)ᵐᵒᵖ ≃+* columnRing E U D :=
  RingEquiv.op (U.prodEquivOfIsCompl D h).symm.conjRingEquiv

theorem corner_change_iff (a : (End E V)ᵐᵒᵖ) :
    cornerChange U D h a ∈ cornerIdeal E U D ↔ ∀ x, a.unop x ∈ U := by
  let f := U.prodEquivOfIsCompl D h
  change (∀ z, (f.symm (a.unop (f z))).2 = 0) ↔ _
  constructor
  · intro he x
    obtain ⟨z,rfl⟩ := f.surjective x
    exact (split_zero U D h _).mp (he z)
  exact fun ha z => (split_zero U D h _).mpr (ha _)

theorem corner_change_map (I : Ideal (End E V)ᵐᵒᵖ)
    (hi : ∀ a, a ∈ I ↔ ∀ x, a.unop x ∈ U) :
    I.map (cornerChange U D h).toRingHom = cornerIdeal E U D := by
  let f := cornerChange U D h
  ext c
  rw [Ideal.mem_map_iff_of_surjective (cornerChange U D h).toRingHom f.surjective]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (corner_change_iff U D h a).mpr ((hi a).mp ha)
  intro hc
  obtain ⟨a,rfl⟩ := f.surjective c
  exact ⟨a,(hi a).mpr ((corner_change_iff U D h a).mp hc),rfl⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

