module

public import Isomorphism.LogSquared.FrameRAM.ColumnMotion

@[expose] public section

/-! # A single diagonal entry of the identity lift determines the normalizing scalar -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Position.Batches
namespace ColumnRows
variable {K G : Type} [Field K] [Group G] {m : ℕ} (ρ : ProjectiveRight K G (Fin m → K))

def scale : Kˣ := (Ordinary.lift_scale ρ).choose

theorem identity (i : Fin m) :
    ρ.act 1 (Pi.single i 1) i = ((scale ρ)⁻¹).val := by
  have a := (Ordinary.lift_scale ρ).choose_spec 1 (Pi.single i 1)
  rw [Ordinary.lift_one] at a
  have e := congrFun a i
  rw [Pi.single_eq_same,Pi.smul_apply,smul_eq_mul] at e
  apply (scale ρ).mul_right_inj.mp
  rw [Units.mul_inv]
  exact e.symm

theorem normalized (g : G) (r l : Fin m) :
    (Ordinary.normalize ρ).act g (Pi.single r 1) l =
      (scale ρ).val * ρ.act g (Pi.single r 1) l :=
  congrFun ((Ordinary.lift_scale ρ).choose_spec g (Pi.single r 1)) l

end ColumnRows

end GI.LogSquared.FrameRAM
end
