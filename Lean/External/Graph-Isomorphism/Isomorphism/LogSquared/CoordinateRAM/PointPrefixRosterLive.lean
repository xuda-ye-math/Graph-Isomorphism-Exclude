module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixAlphabet

@[expose] public section

/-! # Recover the actual frame enumeration from its alphabet sizes and the paid scale -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

open GI.LogSquared.Positions.Mixed

variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    {u : ∀ i, Stored (d i)} {l : ∀ i, Reached (d i)}
    (b : ∀ i, (l i).Hit (u i))

open PrefixRead

theorem orderedFrames (h : Names Γ x) (width : Num Γ r) (room : JobTape.Room Γ r)
    (sizes : Sizes Γ x) :
    Archive.Visible Γ (fun i => (decks b i).frame) (fun i => (decks b i).D.frames) := by
  obtain ⟨m,hm,bound⟩ := room
  have nv := sizes.total h
  have nf := nv.congr (fun i => (x i).forms_size.symm)
  exact Roster.scan (v := fun i => (x i).vectorList) (f := fun i => (x i).formList)
    nv nf ((Num.const Γ 4).mul width) (Cap.fixed_power hm 16)
    (fun i _ hd => (x i).frameCount (d i).layout (bound i) hd)

theorem prefixOfCommands (h : Names Γ x) (cap : JobTape.HasRoom Γ x) (width : Num Γ r)
    (room : JobTape.Room Γ r) (sizes : Sizes Γ x)
    (v : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      Commands Δ (decks b ∘ e)) :
    PrefixInputs b Γ :=
  prefixOfFields b h cap width ⟨orderedFrames b h width room sizes,v⟩

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
