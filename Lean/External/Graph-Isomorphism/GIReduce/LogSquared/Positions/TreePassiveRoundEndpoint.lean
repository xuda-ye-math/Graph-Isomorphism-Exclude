module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPrimaryScalar

@[expose] public section

/-!
# Every simple cyclic endpoint descends to its own image with unchanged prime dimension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service Function GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Classical.Natural
variable {G H X Y : Type} [Group G] [Group H]
    {p d : ℕ} [Fact p.Prime] {α : Type} (j : Cyclic (ZMod p) G d α)
    (D : Domain G X) (E : Domain H Y) (f : G →* H)

def endpointDomain : Domain j.H X where
  ρ := D.ρ.comap j.incl
  faithful := by
    intro a b h
    apply j.injective
    apply D.ρ.eq_of_act_eq D.faithful
    intro x
    have he := DFunLike.congr_fun (congrArg Inv.inv h) x
    rw [RightAction.inv_toPerm_apply,RightAction.inv_toPerm_apply] at he
    exact he
  points := D.points
  covers := D.covers
  nodup := D.nodup

def simpleJob := InnerIrreducible j.task.action (MonoidHom.id j.H)

local notation "proj₁" => MonoidHom.comp f (Cyclic.incl j)

theorem endpoint_primary (hp : IsPGroup p f.ker) : IsPGroup p (proj₁).rangeRestrict.ker := by
  apply (hp.comap_of_injective j.incl j.injective).to_le
  intro x hx
  exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq G] [DecidableEq H]
    (hp : IsPGroup p f.ker) (hi : simpleJob j)

omit [DecidableEq X] [DecidableEq G] [DecidableEq H] in
include D hp hi in
theorem endpoint_scalar : scalarFibre j.task (proj₁).rangeRestrict := by
  let _ := Finite.of_injective _ (endpointDomain j D).faithful
  let _ := charP_of_injective_algebraMap (algebraMap (ZMod p) j.F).injective p
  exact primary_scalar _ _ (endpoint_primary j f hp) hi

def fibreImage (hs : scalarFibre j.task (proj₁).rangeRestrict) : Cyclic (ZMod p) H d α := by
  let _ : DecidableEq j.H := j.injective.decidableEq
  let U := endpointDomain j D
  let τ := siftSection U E proj₁ j.seeds
  have hr := siftSection_right U E proj₁ j.seeds
  have ho := siftSection_one U E proj₁ j.seeds
  refine { H := (proj₁).range
           incl := (proj₁).range.subtype
           injective := (proj₁).range.subtype_injective
           seeds := rangeSeeds E proj₁ j.seeds
           F := j.F
           V := j.V
           C := j.C
           task := throughImage j.task (proj₁).rangeRestrict hs τ hr ho
           x := j.x
           y := j.y
           size := j.size
           restore := fun a => j.restore ?_ }
  rw [throughImage_set j.task _ hs τ hr ho]
  exact sectionAnswer U E proj₁ j.seeds a

def endpointImage : Cyclic (ZMod p) H d α :=
  fibreImage j D E f (endpoint_scalar j D f hp hi)

end Passive

end Mixed
end GI.LogSquared.Positions
end

