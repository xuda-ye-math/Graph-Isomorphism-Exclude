module

public import Isomorphism.LogSquared.FrameRAM.SummandCutBudget
public import Isomorphism.LogSquared.FrameRAM.SummandAxisRead

@[expose] public section

/-! # Restrict each pure factor list to the actual retained group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.RadicalFree GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Division
variable (s : Division)

abbrev π := remainder s.q s.P s.cut
theorem onto : Function.Surjective s.π := remainder_onto _ (MatrixImage.onto s.v) _ _
abbrev into := slice s.q s.P s.cut

variable (j : s.live)
abbrev raw := (s.plan.axis j.val).map s.base.subtype

theorem inside : listGroup (s.raw j) ≤ s.group := by
  have hm : listGroup (s.raw j) = (listGroup (s.plan.axis j.val)).map s.base.subtype :=
    listGroup_map _ _
  rw [hm]
  rintro _ ⟨g,hg,rfl⟩
  apply (retained_iff _ _ _ g.property).mpr
  funext i
  have h := (s.plan.axis_iff j.val g).mp hg
  exact h i.val (fun he => j.property (he ▸ i.property))

abbrev pure := GI.Service.liftList s.group (s.raw j) (s.inside j)

theorem pure_correct : listGroup (s.pure j) = pureGroup s.π j := by
  have hm : listGroup (s.raw j) = (listGroup (s.plan.axis j.val)).map s.base.subtype :=
    listGroup_map _ _
  rw [pure,GI.Service.liftList_eq,hm]
  ext x
  have e : s.into x ∈ listGroup (s.plan.axis j.val) ↔
      (GI.Vector.Source.project s.π (fun y => y ≠ j)) x = 1 := by
    refine (s.plan.axis_iff _ _).trans ?_
    constructor
    · intro h
      funext i
      exact h i.val.val (fun he => i.property (Subtype.ext he))
    intro h i hi
    by_cases a : i ∈ s.cut
    · have ht := (retained_iff s.q s.P s.cut (s.into x).property).mp x.property
      exact congrFun ht ⟨i,a⟩
    exact congrFun h ⟨⟨i,a⟩,fun he => hi (congrArg Subtype.val he)⟩
  exact (mem_map_iff_mem s.base.subtype_injective (x := s.into x)).trans e

abbrev radicalRows := GI.Service.liftList s.group (MatrixImage.generators s.v)
  (show listGroup (MatrixImage.generators s.v) ≤ s.group from
    ((MatrixImage.computed s.v).node.generated.le.trans
      ((MatrixImage.ker s.v).ge.trans (radical_retained s.q s.P s.cut))))

theorem radical_correct : listGroup s.radicalRows = s.π.ker := by
  rw [radicalRows,GI.Service.liftList_eq,(MatrixImage.computed s.v).node.generated,
    π,remainder_ker]
  exact congrArg (fun K : Subgroup s.v.H => K.subgroupOf s.group) (MatrixImage.ker s.v).symm
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
