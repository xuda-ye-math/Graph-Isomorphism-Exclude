module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectCenter
public import Isomorphism.LogSquared.FrameRAM.LocalDetectTwice

@[expose] public section

/-! # Testing the central quotient and all noncentral rows -/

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
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open DualAxis.Detect

theorem Read.large (d : Read Γ a) {b : α → ℕ} (hb : Num Γ b) :
    Num Γ (fun i => bit (Large (b i) (a i).G)) := by
  let n := fun i => (a i).order
  let x := fun z : Σ i, Fin (n i) => (a z.1).labels.rows.get z.2
  let l := d.lift n
  have hx := numbered (Γ := Γ) (fun i => (a i).labels)
  have v := every (fun i => (a i).labels) d.order
    (fun i t => t ∉ Subgroup.center (a i).G → Detect.hull t = ⊤)
    (implies (bit_not (l.center (g := x) hx)) ((l.hull (g := x) hx).full l))
  apply (bit_and (power_smaller hb d.centralOrder) v).congr
  exact fun _ => congrArg bit (propext ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.size,h.generate⟩⟩)

theorem Paired.accept (d : Paired Γ f) {b : α → ℕ} (hb : Num Γ b) (hg : Label Γ g) :
    Num Γ (fun i => bit (Large (b i) (Detect.twice (g i)))) :=
  ((d.twice hg).cut d).toRead.large hb
end Local

end Node

end GI.LogSquared.FrameRAM
end
