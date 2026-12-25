module

public import Isomorphism.LogSquared.FrameRAM.LocalPanelTests
public import Isomorphism.LogSquared.FrameRAM.LocalPanelAction

@[expose] public section

/-! # Reading all generators of the regular terminal action -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

theorem ListRead.pull {z : α → List Tables} (h : ListRead Γ z)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    ListRead Δ (z ∘ e) := by
  refine ⟨h.count.weaken inc,?_⟩
  intro γ Ξ k w
  exact h.atIndex (Loaded.extend inc w)

namespace Panel
variable {r W u : α → ℕ} {v : α → Node} {p : ∀ i, Panel (v i) (r i) (W i) (u i)}

def Codes (Γ : Formula.Context α) (p : ∀ i, Panel (v i) (r i) (W i) (u i)) :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ y : ∀ i, (v (e i)).H, Scan.Table Δ (fun i => (v (e i)).act (y i)) →
      Word Δ (fun i => Codec.nat.list.put ((p (e i)).stock.code
        ((v (e i)).passiveMap.rangeRestrict (y i))))

theorem generators (h : ListRead Γ (fun i => (p i).stock.pool)) (d : Data Γ v)
    (c : Codes Γ p) : PassiveView.seedsAt (fun i => (p i).view) Γ (fun i => (p i).order) := by
  let n := fun i => (v i).seeds.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hj := Atom.Probe.entries (l := fun i => (v i).seeds) (f := fun i => (v i).act)
    d.seeds d.degree
  let y := fun z : Σ i, Fin (n i) => (v z.1).seeds.get z.2
  have hy := c inc y hj
  exact moves (Γ := Γ.bindFin n) (v := fun z => v z.1) (r := fun z => r z.1)
    (W := fun z => W z.1) (u := fun z => u z.1) (p := fun z => p z.1) (h.pull inc) y hy

end Panel
end Local

end Node

end GI.LogSquared.FrameRAM
end
