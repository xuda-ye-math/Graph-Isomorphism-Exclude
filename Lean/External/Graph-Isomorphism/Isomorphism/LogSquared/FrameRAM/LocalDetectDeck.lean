module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectProduct

@[expose] public section

/-! # Faithful regular permutations of each recognized simple quotient -/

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
variable {p r : α → ℕ} {k : ∀ i, High (a i).G (p i) (r i)}
variable {j : ∀ i, (k i).I}
namespace Paired
variable (d : Paired Γ f) (hr : Num Γ r)
    (hj : Num Γ (fun i => Roster.rank ((a i).positions (k i)).after (j i)))
include d hr hj

theorem simpleMark (x : ∀ i, (k i).T (j i))
    (hx : Num Γ (fun i => (((a i).simple (k i) (j i)).rank (x i)).val)) :
    Scan.Table Γ (fun i => ((a i).simple (k i) (j i)).act (x i)) := by
  let b := fun i => (a i).simple (k i) (j i)
  let n := fun i => (b i).n
  apply Scan.table (d.factorTable hr hj).length
  exact (d.lift n).simpleMul (k := fun z => k z.1) (j := fun z => j z.1)
    (hr.liftFin n) (hj.liftFin n) (fun z => x z.1) (fun z => (b z.1).rows.get z.2)
    (hx.liftFin n) ((Num.finIndex Γ n).congr fun z =>
      (congrArg Fin.val ((b z.1).rank.apply_symm_apply z.2)).symm)

omit d hr hj in
theorem fromMarks {b : α → ModelPlay.Presentation} (v : Num Γ (fun i => (b i).n))
    (m : Scan.Table (Γ.bindFin (fun i => (b i).n))
      (fun z => (b z.1).act ((b z.1).rows.get z.2))) :
    MatchPlay.Ready Γ (fun i => MatchPlay.Deck.full (b i)) := by
  refine ⟨v,?_⟩
  exact Atom.Probe.mapTables (l := fun i => (b i).rows) (fun i => (b i).act) v m

set_option maxHeartbeats 470000 in
theorem simpleDeck :
    MatchPlay.Ready Γ (fun i => MatchPlay.Deck.full ((a i).simple (k i) (j i))) := by
  let b := fun i => (a i).simple (k i) (j i)
  let n := fun i => (b i).n
  have v : Num Γ n := (d.factorTable hr hj).length
  refine fromMarks (b := b) v ?_
  have u := (d.lift n).simpleMark (k := fun z => k z.1) (j := fun z => j z.1)
    (hr.liftFin n) (hj.liftFin n) (fun z => (b z.1).rows.get z.2)
    ((Num.finIndex Γ n).congr fun z =>
      (congrArg Fin.val ((b z.1).rank.apply_symm_apply z.2)).symm)
  exact u
end Paired
end Local

end Node

end GI.LogSquared.FrameRAM
end
