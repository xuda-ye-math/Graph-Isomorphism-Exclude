module

public import Isomorphism.LogSquared.FrameRAM.SweepCurrent

@[expose] public section

/-! # Uniform batch selection with just an index and a successful coset as extra inputs -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower coeffAlg coeffTower oppTower
open GI.RAM.Auxiliary.SingleExponential Support
variable {a : α → Node}

variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    {D : ∀ i, (a i).Book (l i)} {p : ∀ i, (a i).Model} {R : ∀ i, Model.Room (p i)}


variable (main : CFSG) (h : Entry Γ a l) (points : PointsRead Γ a ys)
    (context : ContextData Γ a l p R D)
    (coeff : Nonunit.Visible Γ (fun i => (a i).scalarBasis))
    (scale : Scale Γ a) (large : ∀ i, (a i).z.M < (a i).v.active)
    (down : Below Γ a)
include main h points context coeff scale large down

theorem Entry.filters {k : α → ℕ} (span : SpanRead Γ a l k) :
    ∃ f : ∀ i, (a i).Filters (l i) (k i), FilterRead Γ (a := a) (l := l) k f := by
  let T := Σ i, Fin (words (l i).length (k i)).length × GeneratorCoset (a i).H
  let e := fun q : T => q.1
  let j := fun q : T => q.2.1
  let c := fun q : T => q.2.2
  let U := fun q => ones (j q).val
  let V := fun q => (a (e q)).output (some (c q))
  let Ω := ((Γ.reindex e).adjoin U).adjoin V
  have inc : Inclusion Γ Ω e := ⟨fun key => some (some key),fun _ _ => rfl⟩
  have hj : Num Ω (fun q => (j q).val) := Word.input Ω (some none)
  have hc : Word Ω V := Word.input Ω none
  obtain ⟨r,hr⟩ := (h.pull inc).currentBatch main (points.pull inc) (context.pull inc)
    (coeff.weaken inc) (scale.transport inc (fun _ => rfl)) (fun q => large (e q))
    (Below.pull down inc) (span.pull inc) j hj c hc
  refine ⟨fun i m g => r ⟨i,m,g⟩,?_⟩
  intro β Δ f sub m g hm hg
  apply hm.ones.letWord
  let W := fun i => ones (m i).val
  let Z := fun i => (a (f i)).output (some (g i))
  apply (show Word (Δ.adjoin W) Z from hg.pull id some (fun _ _ => rfl)).letWord
  apply hr.pull (Δ := (Δ.adjoin W).adjoin Z)
    (fun i => ⟨f i,m i,g i⟩) (Option.map (Option.map sub.port))
  rintro (_ | (_ | key)) i
  · rfl
  · rfl
  · exact sub.value key i

end Node

end GI.LogSquared.FrameRAM
end
