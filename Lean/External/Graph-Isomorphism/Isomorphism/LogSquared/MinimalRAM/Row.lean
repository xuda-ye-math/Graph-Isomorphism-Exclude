module

public import Isomorphism.LogSquared.MinimalRAM.Join
public import Isomorphism.LogSquared.MinimalRAM.Correct
public import Isomorphism.LogSquared.QuotientRAM.FactorRequest

@[expose] public section

/-! # A block for every conjugate of a chief-factor seed -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



namespace Row

variable {m : ℕ} {c : Cover (Fin m)} (P : Piece c)

def part (g : c.group) : Block P.group P.sectionImage m where
  act := P.action
  faithful := c.group.subtype_injective.comp P.group.subtype_injective
  q := P.projection
  s := P.row P.seedList g
  r := P.job.relations
  kernel := P.job.kernel_generated
  saturated := by
    rw [P.lifted]
    intro y hy
    change P.projection y ∈ P.job.seed.moved g
    rw [MonoidHom.mem_ker] at hy
    rw [hy]
    exact one_mem _
  simple := (P.properties g).2.1

def step (x : c.group) := (MulAut.conjNormal (H := P.group) x⁻¹).toMonoidHom

theorem at_step (x : c.group) (z : P.group) :
    (P.projection (step P x z)).val = (c.project x)⁻¹ * (P.projection z).val * c.project x := by
  change c.project (x⁻¹ * z.val * (x⁻¹)⁻¹) = _
  rw [inv_inv,map_mul,map_mul,map_inv]
  rfl

theorem stable (x g : c.group) : (part P g).Stable (step P x) := by
  intro z hz
  change P.projection z = 1 at hz
  apply Subtype.ext
  change (P.projection _).val = _
  rw [at_step,hz,Subgroup.coe_one,mul_one,inv_mul_cancel]

def single (x g : c.group) := (part P g).component (step P x) (stable P x g)

def collected (x : c.group) : P.group := (P.representatives.map (single P x)).prod

theorem in_factor (x g : c.group) :
    P.projection (single P x g) ∈ P.component P.seedList g :=
  (part P g).belongs _ _

end Row

end GI.LogSquared.MinimalRAM
end
