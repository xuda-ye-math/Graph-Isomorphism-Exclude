module

public import Isomorphism.LogSquared.FrameRAM.LocalTapeRun
public import Isomorphism.LogSquared.MatchRAM.Fibers

@[expose] public section

/-! # Passing between local ranks and the regular permutation representation -/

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

def Space.display (b : Space) : ModelPlay.Presentation :=
  ⟨b.G,b.group,Classical.typeDecidableEq b.G,b.labels⟩

theorem Space.rank (b : Space) (x : b.G) : (b.display.rank x).val = b.label x := by
  have h : b.display.rank.symm (Roster.position b.labels x) = x := Roster.retrieve _ _
  exact congrArg Fin.val ((congrArg b.display.rank h.symm).trans
    (b.display.rank.apply_symm_apply _))

namespace Read
variable (d : Read Γ a)
include d
theorem regularTable (hg : Label Γ g) :
    Scan.Table Γ (fun i => (a i).display.act (g i)) := by
  let n := fun i => (a i).order
  apply Scan.table d.order
  apply ((d.lift n).mul (g := fun z : Σ i, Fin (n i) => g z.1)
    (h := fun z : Σ i, Fin (n i) => (a z.1).labels.rows.get z.2)
    (hg.liftFin n) (numbered _)).congr
  exact fun _ => (Space.rank _ _).symm

theorem recover (hg : Scan.Table Γ (fun i => (a i).display.act (g i))) : Label Γ g := by
  have w := d.one.congr fun i => ((a i).rank 1).symm
  apply (hg.apply (j := fun i => (a i).display.rank 1) w).congr
  intro i
  let b := (a i).display
  change (b.rank ((show b.G from g i) * b.rank.symm (b.rank 1))).val = _
  rw [Equiv.symm_apply_apply,mul_one]
  exact (a i).rank _

theorem deck : MatchPlay.Ready Γ (fun i => MatchPlay.Deck.full (a i).display) := by
  refine ⟨d.order,?_⟩
  let n := fun i => (a i).order
  apply Atom.Probe.mapTables (l := fun i => (a i).labels.rows) (fun i => (a i).display.act) d.order
  exact (d.lift n).regularTable (g := fun z : Σ i, Fin (n i) => (a z.1).labels.rows.get z.2)
    (numbered _)
end Read
end Local

end Node

end GI.LogSquared.FrameRAM
end
