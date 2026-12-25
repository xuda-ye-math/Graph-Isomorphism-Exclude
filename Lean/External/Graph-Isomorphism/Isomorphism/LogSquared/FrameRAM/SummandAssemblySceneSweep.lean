module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblySceneAccess

@[expose] public section

/-! # Visit precisely the retained right cosets and merge the projected solutions -/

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
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
attribute [local instance] jointDefect_normal
namespace Scene
open GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower coeffAlg coeffTower oppTower

theorem covered (d : Scene) (n : ℕ) (size : d.a.s.group.index ≤ n) :
    Covers d.a.s.group (d.a.s.tails n) := by
  let _ := Finite.of_injective _ d.src.faithful
  exact (keep_output d.a.s.q d.a.s.P d.a.s.cut d.a.s.table d.src.panelDomain d.src.seeds
    d.src.seed_top n size).1.covers

variable {d : α → Scene} (h : Read Γ (fun i => (d i).a))
    (z : Data Γ (fun i => (d i).src)) (u : Nonunit.Visible Γ (fun i => (d i).src.scalarBasis))

def Branches (Γ : Formula.Context α) (d : α → Scene) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ t : ∀ i, (d (e i)).src.H,
      Read Δ (fun i => (d (e i)).a) →
      Data Δ (fun i => ((d (e i)).start (t i)).before) →
      Nonunit.Visible Δ (fun i => ((d (e i)).start (t i)).before.scalarBasis) →
      Solved Δ (fun i => ((d (e i)).start (t i)).before)

include h z u in
theorem sweep {n : α → ℕ} (bound : ∀ i, (d i).a.s.group.index ≤ n i)
    (rs : PermList Γ (fun i => ((d i).a.s.tails (n i)).map (d i).src.act))
    (solve : Branches Γ d) :
    Solved Γ (fun i => (d i).src) := by
  apply Covered.solve z (fun i => (d i).a.s.group) (fun i => (d i).a.s.tails (n i))
    rs (fun i => (d i).covered _ (bound i))
  intro β Δ e inc t ht
  have k := h.pull inc
  have w := u.weaken inc
  have b := input (d := d ∘ e) k t ht (z.pull inc) w
  exact result (d := d ∘ e) k t (solve inc t k b w)
end Scene
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
