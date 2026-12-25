module

public import GIReduce.LogSquared.Positions.TreePassiveRoundImageBounds

@[expose] public section

/-!
# Descend normalized projective operators along a section of a scalar kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service Function GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
variable {G H F C V : Type} [Group G] [Group H] [Field F] [Ring C] [Algebra F C]
    [AddCommGroup V] [Module F V] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (A : Context F G V C) (f : G →* H)

def scalarFibre : Prop :=
  ∀ g ∈ f.ker, ∃ c : Fˣ, ∀ x, A.action.act g x = (c : F) • x

variable (hs : scalarFibre A f) (lift : H → G)
    (hl : RightInverse lift f) (ho : lift 1 = 1)

include hs in
theorem scalar_fibre_eq (a b : G) (he : f a = f b) :
    ∃ c : Fˣ, ∀ x, A.action.act a x = (c : F) • A.action.act b x := by
  obtain ⟨d,hd⟩ := hs (a*b⁻¹) (by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel])
  obtain ⟨c,hc⟩ := A.action.act_mul (a*b⁻¹) b
  rw [inv_mul_cancel_right] at hc
  refine ⟨c*d, fun x => ?_⟩
  rw [hc,hd,map_smul,Units.val_mul,mul_smul]

include hs hl ho in
def throughImage : Context F H V C where
  action := {
    act h := A.action.act (lift h)
    act_mul g h := by
      obtain ⟨d,hd⟩ := scalar_fibre_eq A f hs (lift (g*h)) (lift g * lift h)
        (by rw [hl _,map_mul,hl _,hl _])
      obtain ⟨c,hc⟩ := A.action.act_mul (lift g) (lift h)
      exact ⟨d*c,fun x => by rw [hd,hc,Units.val_mul,mul_smul]⟩ }
  one x := by change A.action.act (lift 1) x = x; rw [ho,A.one]
  commutes g := A.commutes (lift g)

theorem rescale_unit (c : Fˣ) (u : Cˣ) (x : V) :
    op ((↑(Units.map (algebraMap F C).toMonoidHom c * u)) : C) • x =
      op u.val • ((c : F) • x) := by
  rw [Units.val_mul,op_mul,mul_smul]
  change op u.val • op (algebraMap F C (c : F)) • x = _
  rw [Algebra.algebraMap_eq_smul_one,op_smul,op_one,smul_assoc,one_smul]

include hs hl ho in
theorem throughImage_set (x y : V) :
    mixedSet A.action C x y =
      f ⁻¹' mixedSet (throughImage A f hs lift hl ho).action C x y := by
  ext g
  change (∃ u : Cˣ, op u.val • A.action.act g x = y) ↔
    ∃ u : Cˣ, op u.val • A.action.act (lift (f g)) x = y
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨c,hc⟩ := scalar_fibre_eq A f hs g (lift (f g)) (hl _).symm
    exact ⟨Units.map (algebraMap F C).toMonoidHom c * u, by rw [rescale_unit,← hc,hu]⟩
  rintro ⟨u,hu⟩
  obtain ⟨c,hc⟩ := scalar_fibre_eq A f hs (lift (f g)) g (hl _)
  exact ⟨Units.map (algebraMap F C).toMonoidHom c * u, by rw [rescale_unit,← hc,hu]⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

