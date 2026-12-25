module

public import Isomorphism.LogSquared.FrameRAM.PassiveData

@[expose] public section

/-! # Decode the entire small-section reply in the incoming permutation action -/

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
open GI.LogSquared.Wide.Wire.CoordinatePlay

namespace PassiveView
variable {r W : α → ℕ} {b : ∀ i, PassiveView (a i) (r i) (W i)}
    {u : ∀ i, Chart (b i)}

theorem Paired.restore (w : Paired Γ u) (h : Data Γ a)
    (solved : Solved Γ (fun i => (u i).node)) : Solved Γ a := by
  obtain ⟨z,hw,ok⟩ := solved
  let f := fun i => (u i).node.output (z i)
  let Ω := Γ.adjoin f
  have inc : Inclusion Γ Ω id := ⟨some,fun _ _ => rfl⟩
  refine ⟨z,hw.letWord ?_,fun i => (ok i).trans (u i).same⟩
  exact PointBoard.transferReply (Γ := Ω) (G := fun i => (a i).H) (fun i => (u i).read)
    (fun i => (a i).act) (fun i => (u i).node.faithful) (fun i => (a i).seeds)
    (fun i => (a i).seed_top) (w.degree.weaken inc) (h.degree.weaken inc)
    (w.seeds.weaken inc) (h.seeds.weaken inc) z (Word.input Ω none)

theorem Paired.reduce (w : Paired Γ u) (h : Data Γ a)
    (solve : Data Γ (fun i => (u i).node) →
      (∀ i, Group.IsSolvable (u i).node.passiveImage) →
      Solved Γ (fun i => (u i).node)) : Solved Γ a :=
  w.restore h (solve (w.data h) fun i => (u i).solvable)

end PassiveView

end Node

end GI.LogSquared.FrameRAM
end
