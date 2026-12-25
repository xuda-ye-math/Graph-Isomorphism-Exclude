module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualFinish

@[expose] public section

/-! # Uniform panel program allowing further dual calls after the sweep -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open DualAxis FrameTree FrameTree.Levels
namespace Dual
open GI.Service Support
variable {g : α → Control} {f : α → Policy}
  {a : α → Node} {j : ∀ i, Trail (g i).root.a (a i)} {p : ∀ i, (a i).Model}

set_option maxHeartbeats 660000 in
theorem active (main : CFSG) (bd : Boundary Γ g) (u : Prepared Γ (roots g) a j p) (f : α → Policy)
    (h : ∀ i, (a i).z.M < (a i).v.active) : Returned Γ g a f := by
  have b : Entry Γ a (orders j) := u.localBase.entry
  let play := fun i => (g i).shell.usePolicy (f i)
  obtain ⟨s,m,t,c⟩ := schedule main play u h (b.spans u.scale)
  let X := fun i => (a i).output (swept (screens (m i)))
  let l := fun i => (actual (s i) (m i)).map (g i).shell.stamp
  have z : Stage Γ (fun i => dialogue (f i) (l i)) X := by
    intro β Δ e inc
    exact Shell.stage (s := fun i => actual (s i) (m i)) (f := f) (p := fun i => (g i).shell)
      (y := X) bd.header (runSweep b (b.spans u.scale) t) inc
  have inc : Inclusion Γ (Γ.adjoin X) id := ⟨some,fun _ _ => rfl⟩
  have v := finish (bd.pull inc) (u.pull inc) f h (fun i => swept (screens (m i)))
    (Word.input (Γ.adjoin X) none) (fun i => sweep_keeps _ _)
    (fun i y eq => sweep_safe _ (b.full i) rfl y eq)
  obtain ⟨d,y,run,ok⟩ := compress (u.pull inc) v
  unfold Returned
  apply follow (s := l) (w := X) z
  refine ⟨d,y,run,?_⟩
  intro i
  obtain ⟨he,le⟩ := (g i).x.enough (g i).header (c i) (u.pos i)
    (Filters.accounted (m i) (b.distinct i) (b.full i) (h i) rfl) (ok i).2.2
  refine ⟨(ok i).1,?_,le⟩
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    exact (g i).inside t (he t ht)
  exact (ok i).2.1 v hv

theorem terminal (b : Boundary Γ g) (u : Prepared Γ (roots g) a j p)
    (f : α → Policy) (h : ∀ i, (a i).v.active ≤ (a i).z.M) : Returned Γ g a f := by
  have v := b.leaf (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ u h
  obtain ⟨z,w⟩ := v.shortReply u.localBase.entry.degree
  exact ⟨fun _ => [],_,done w,fun i => ⟨⟨z i,rfl⟩,by simp,(g i).x.minimum (u.pos i)⟩⟩

theorem step (main : CFSG) (b : Boundary Γ g) (u : Prepared Γ (roots g) a j p)
    (f : α → Policy) : Returned Γ g a f := by
  have h : Entry Γ a (orders j) := u.localBase.entry
  unfold Returned
  apply branch (h.toWeights.stop h.cutoff)
  · let e := @Subtype.val α (fun i => (a i).v.active ≤ (a i).z.M)
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact terminal (b.pull inc) (u.pull inc) (f ∘ e) (fun i => i.property)
  let e := @Subtype.val α (fun i => ¬(a i).v.active ≤ (a i).z.M)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact active main (b.pull inc) (u.pull inc) (f ∘ e) (fun i => Nat.lt_of_not_ge i.property)
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
