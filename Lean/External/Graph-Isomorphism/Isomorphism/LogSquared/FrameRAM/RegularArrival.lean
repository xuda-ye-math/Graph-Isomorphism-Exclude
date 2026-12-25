module

public import Isomorphism.LogSquared.FrameRAM.RegularActions

@[expose] public section

/-! # Enter the numbered passive product and recover the complete result -/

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
namespace PassiveView
attribute [local instance] restrict tower
variable {a : α → Node} {r W k cap : α → ℕ}
    (p : ∀ i, PassiveView (a i) (r i) (W i))
    {d : ∀ i, RegularOrder (p i).family.T (p i).Z}

abbrev seedsAt (Γ : Formula.Context α)
    (d : ∀ i, RegularOrder (p i).family.T (p i).Z) :=
  RegularOrder.Moves (Γ.bindFin fun i => (a i).seeds.length)
    (fun z => d z.1)
    (fun z => (p z.1).job.incl ((a z.1).seeds.get z.2))

theorem paired (h : RegularOrder.Read Γ d) (z : Data Γ a) (s : seedsAt p Γ d) :
    Paired Γ (fun i => (p i).numbered (d i)) := by
  have count : Num Γ (fun i => (a i).seeds.length) :=
    z.seeds.count.congr fun _ => List.length_map _
  exact ⟨h.degree,h.list (fun i => (a i).seeds) (fun i => (p i).job.incl) count s⟩

theorem numberedEntry (h : RegularOrder.Read Γ d) (z : Data Γ a) (s : seedsAt p Γ d)
    (hr : Num Γ r) (hw : Num Γ W) (space : Num Γ cap)
    (fits : ∀ i, 2^(W i + (r i)^2) ≤ cap i)
    (hs : ∀ i, k i ≤ 2^r i) (bound : ∀ i, W i ≤ k i * r i) :
    Entry Γ (targets p d) (fun i => (d i).sites.rows) :=
  install (fun i => (p i).numbered (d i)) ((paired p h z s).data z)
    ((portTests p h).weights (fun _ _ => rfl)) hr hw space fits hs bound

theorem restore (h : RegularOrder.Read Γ d) (z : Data Γ a) (s : seedsAt p Γ d)
    (solved : Solved Γ (targets p d)) : Solved Γ a :=
  (paired p h z s).restore z solved

end PassiveView

end Node

end GI.LogSquared.FrameRAM
end
