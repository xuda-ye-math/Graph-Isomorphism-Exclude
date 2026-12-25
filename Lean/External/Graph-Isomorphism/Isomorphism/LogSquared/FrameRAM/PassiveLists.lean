module

public import Isomorphism.LogSquared.FrameRAM.PassiveKernel

@[expose] public section

/-! # Supply the kernel lists and the empty passive action without advice -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

variable {ys : ∀ i, List (a i).Y}

theorem PointsRead.rows (h : PointsRead Γ a ys) (hn : Num Γ (fun i => (a i).degree))
    (J : ∀ i, Subgroup (a i).H) (s : ∀ i, List (J i))
    (hs : PermList Γ (fun i => (s i).map ((a i).repr (J i)))) :
    PermList Γ (fun i => ((a i).silentRows (J i) (ys i) (s i)).map ((a i).repr (J i))) := by
  apply SmallMeet.run _ (fun i => (a i).repr_inj (J i)) hn s h.count hs
    (fun i => (a i).fixes (J i) (ys i)) h.count
    (fun i => (a i).point_cap _ _ (h.full i))
  intro β Δ e inc j hj g hg
  exact h.tests inc j hj (fun i => (g i).val) hg

theorem trivialPoints (y : ∀ i, (a i).Y) (small : ∀ i, Subsingleton (a i).Y) :
    PointsRead Γ a (fun i => [y i]) := by
  refine ⟨fun i x => List.mem_singleton.mpr ((small i).allEq _ _),Num.const _ 1,?_⟩
  intro β Δ e inc j hj g hg
  apply (Num.const Δ 1).congr
  intro i
  apply Eq.symm
  apply bit_true
  rw [RightAction.mem_stabilizer]
  exact (small _).allEq _ _

end Node

end GI.LogSquared.FrameRAM
end
