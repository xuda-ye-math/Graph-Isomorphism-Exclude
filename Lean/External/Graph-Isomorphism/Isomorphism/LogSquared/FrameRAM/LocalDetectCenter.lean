module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectThreshold

@[expose] public section

/-! # Effective central quotient without enumerating a factorial search space -/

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

theorem Read.center (d : Read Γ a) (hg : Label Γ g) :
    Num Γ (fun i => bit (g i ∈ Subgroup.center (a i).G)) := by
  let n := fun i => (a i).order
  let x := fun z : Σ i, Fin (n i) => (a z.1).labels.rows.get z.2
  let y := fun z : Σ i, Fin (n i) => g z.1
  have hx := numbered (Γ := Γ) (fun i => (a i).labels)
  have hy := hg.liftFin n
  let l := d.lift n
  apply (every (fun i => (a i).labels) d.order (fun i z => z * g i = g i * z)
    (Read.equalLabel (l.mul (g := x) (h := y) hx hy)
      (l.mul (g := y) (h := x) hy hx))).congr
  exact fun _ => congrArg bit (propext Subgroup.mem_center_iff.symm)

def Space.centralTable (b : Space) : Collapse b.G (Central b.G) :=
  ⟨b.labels,QuotientGroup.mk' (Subgroup.center b.G),QuotientGroup.mk'_surjective _⟩

theorem Read.centralTable (d : Read Γ a) :
    Collapse.Visible Γ (fun i => (a i).centralTable) := by
  refine ⟨d.order,?_⟩
  intro β Δ e inc x y hx hy
  let t := d.pull inc
  apply (t.center (t.mul (t.inv (g := x) hx) (h := y) hy)).congr
  intro i
  exact congrArg bit (propext (QuotientGroup.eq (s := Subgroup.center (a (e i)).G) (a := x i) (b := y i)).symm)

theorem Read.centralOrder (d : Read Γ a) :
    Num Γ (fun i => Nat.card (Central (a i).G)) := by
  apply d.centralTable.length.congr
  intro i
  let l := (a i).centralTable.after
  exact (Nat.card_fin _).symm.trans (Nat.card_congr (RegularOrder.number l).symm)
end Local

end Node

end GI.LogSquared.FrameRAM
end
