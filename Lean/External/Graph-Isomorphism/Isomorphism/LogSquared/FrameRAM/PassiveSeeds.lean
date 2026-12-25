module

public import Isomorphism.LogSquared.FrameRAM.PassiveReuse

@[expose] public section

/-! # Keep the existing bits for all generators and for the complete reply -/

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

namespace Profile.Layout

variable {r W u : α → ℕ} {x : ∀ i, (a i).profile.Record (r i) (W i) (u i)}
    (p : ∀ i, Profile.Layout (x i)) (m : ∀ i, (a i).Model)
    (hr : ∀ i, 0 < r i) (h : ∀ i, (a i).Unmarked)

abbrev charts := fun i => chart (p i) (m i) (hr i) (h i)

abbrev nodes := fun i => (charts p m hr h i).node

theorem paired (s : Data Γ a) : PassiveView.Paired Γ (charts p m hr h) := by
  refine ⟨s.degree,Word.congr s.seeds ?_⟩
  intro i
  exact congrArg (Codec.permutation (a i).degree).list.put
    (List.map_congr_left fun g _ => (reuse (p i) (m i) (hr i) (h i) g).symm)

theorem computed (s : Data Γ a) : Data Γ (nodes p m hr h) := by
  refine ⟨s.field,s.n,s.m,s.degree,(paired p m hr h s).seeds,s.left,s.right,?_,?_⟩
  · intro β Δ e inc g y hg hy
    apply s.move inc g y _ hy
    exact Word.congr hg fun i => congrArg (Codec.permutation _).put
      (reuse (p (e i)) (m (e i)) (hr (e i)) (h (e i)) (g i))
  intro β Δ e inc j y hj hy
  exact s.applyCoeff inc j y hj hy

theorem restored (sol : Solved Γ (nodes p m hr h)) : Solved Γ a := by
  obtain ⟨z,hz,ok⟩ := sol
  refine ⟨z,hz.congr ?_,ok⟩
  intro i
  have eq : (charts p m hr h i).read = (a i).act :=
    MonoidHom.ext (reuse (p i) (m i) (hr i) (h i))
  exact congrArg (fun f => Solvable.reply f (z i)) eq

end Profile.Layout

end Node

end GI.LogSquared.FrameRAM
end
