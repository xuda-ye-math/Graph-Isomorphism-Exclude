module

public import Isomorphism.LogSquared.WideRAM.Counts

@[expose] public section

/-! # Reach the last slice of either input frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace FrameScan
open GI.Faithful.Layer
open GI.Quartic.Large.Linear.Engine
variable {y : α → Job} (hy : Job.Reads Γ y)

abbrev path (z : Job) := Stair.route z.F z.hd
abbrev request (z : Job) := Stair.question z.F z.hd

include hy

theorem endpoint : At Γ (fun i => (y i).sample) (fun i => (path (y i)).last) :=
  (traversal First.Quartic.Inflation.Solvable.solver).endpoint
    (phase := .logSquared) (x := fun i => (y i).sample) (fun i => path (y i)) hy.scan (Primitive.start hy.scan) hy.goal
    (fun i => ⟨(y i).F.full,rfl⟩)

theorem upper : Num Γ (fun i => Stair.upper (y i).F (y i).hd) :=
  Order.logOrder hy.scan (endpoint hy) (fun i => (path (y i)).ascending)

theorem question :
    Word Γ (fun i => ShortRead.Second.question (y i).j.measure (request (y i)).pureTop) := by
  have t := ShortRead.parseExact (p := fun i => (y i).sample.t.packet) hy.scan.single
  have w := QuarticProjection.Inflation.segment_word (t := fun i => (y i).sample.t)
    (fun i => (path (y i)).last) (fun i => (path (y i)).ascending) t (endpoint hy)
  exact hy.scan.measure.put.append (Slices.pureTop (t := fun i => request (y i)) w)

end FrameScan

end GI.LogSquared.Wide.Wire
end
