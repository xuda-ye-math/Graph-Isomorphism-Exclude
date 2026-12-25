module

public import Isomorphism.LogSquared.ModelRAM.Symplectic

@[expose] public section

/-! # Faithful central quotients on the given cover elements -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay

variable (d : Presentation)

def conjugate : d.G →* Perm d.n :=
  d.rank.permCongrHom.toMonoidHom.comp ((MulAut.toPerm d.G).comp MulAut.conj)

theorem kernel : (conjugate d).ker = Subgroup.center d.G := by
  ext g
  rw [MonoidHom.mem_ker,Subgroup.mem_center_iff]
  constructor
  · intro h y
    have e := congrArg (fun p : Perm d.n => p (d.rank y)) h
    change d.rank (g * d.rank.symm (d.rank y) * g⁻¹) = d.rank y at e
    rw [Equiv.symm_apply_apply] at e
    exact (mul_inv_eq_iff_eq_mul.mp (d.rank.injective e)).symm
  · intro h
    apply Equiv.ext
    intro i
    change d.rank (g * d.rank.symm i * g⁻¹) = i
    rw [← h, mul_inv_cancel_right,Equiv.apply_symm_apply]

def projective : Central d.G →* Perm d.n :=
  QuotientGroup.lift _ (conjugate d) (kernel d).ge

theorem projective_injective : Function.Injective (projective d) := by
  rw [← MonoidHom.ker_eq_bot_iff,projective,QuotientGroup.ker_lift,kernel]
  rw [eq_bot_iff,Subgroup.map_le_iff_le_comap]
  exact (QuotientGroup.ker_mk' (Subgroup.center d.G)).ge

theorem projective_apply (g : d.G) (j : Fin d.n) :
    projective d (QuotientGroup.mk' _ g) j = d.rank (g * d.rows.get j * g⁻¹) := rfl

end GI.LogSquared.Wide.Wire.MatchPlay
end
