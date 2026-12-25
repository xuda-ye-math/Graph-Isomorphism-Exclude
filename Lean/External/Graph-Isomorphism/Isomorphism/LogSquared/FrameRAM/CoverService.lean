module

public import Isomorphism.LogSquared.FrameRAM.CoverMerge

@[expose] public section

/-! # A uniform subgroup program suffices on a counted cover -/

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

namespace CoverLists
variable {K : ∀ i, Subgroup (a i).H} {n : α → ℕ}
    (d : ∀ i, CoverLists (a i) (K i) (n i))

set_option maxHeartbeats 650000 in
theorem solve (h : Equipped Γ a) (data : Data Γ a)
    (s : PermList Γ (fun i => (d i).basis.map (a i).act))
    (rs : PermList Γ (fun i => (d i).reps.map (a i).act))
    (next : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ t : ∀ j, (a (e j)).H, Equipped Δ (fun j => (d (e j)).child (t j)) →
        Solved Δ (fun j => (d (e j)).child (t j))) :
    Solved Γ a := by
  let T := Σ i, (a i).H
  let e : T → α := Sigma.fst
  let t := fun z : T => z.2
  let f := fun z : T => (Codec.permutation (a (e z)).degree).put ((a (e z)).act (t z))
  let Ω := (Γ.reindex e).adjoin f
  have inc : Inclusion Γ Ω e := ⟨some,fun _ _ => rfl⟩
  have input : Scan.Table Ω (fun z => (a (e z)).act (t z)) := Word.input Ω none
  have step : Equipped Ω (fun z => (d (e z)).child (t z)) :=
    (h.pull inc).current (fun z => (d (e z)).coset (t z)) (s.weaken inc) input
  obtain ⟨r,hr,ok⟩ := next inc t step
  refine close d data rs (fun i u => r ⟨i,u⟩) (fun i u => ok ⟨i,u⟩) ?_
  intro β Δ p j u hu
  apply Word.letWord hu
  apply hr.pull (Δ := Δ.adjoin (fun i =>
    (Codec.permutation (a (p i)).degree).put ((a (p i)).act (u i))))
    (fun i => ⟨p i,u i⟩) (Option.map j.port)
  rintro (_ | k) i
  · rfl
  · exact j.value k i

end CoverLists

end Node

end GI.LogSquared.FrameRAM
end
