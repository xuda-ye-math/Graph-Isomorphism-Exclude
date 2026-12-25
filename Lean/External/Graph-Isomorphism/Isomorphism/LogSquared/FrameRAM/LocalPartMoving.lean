module

public import Isomorphism.LogSquared.FrameRAM.LocalPartAction
public import Isomorphism.LogSquared.FrameRAM.LocalPartFixed

@[expose] public section

/-! # Finding the active summand by a scan of invariant linear forms -/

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
open Submodule

theorem Paired.invariant (d : Paired Γ f) (t : ∀ i, (a i).Forms)
    (ht : Num Γ (fun i => Roster.rank (f i) (t i))) :
    Num Γ (fun i => bit (∀ g, ((a i).act g).toLinearMap.dualMap (t i) = t i)) := by
  let n := fun i => (a i).order
  exact every (fun i => (a i).labels) d.order
    (fun i g => ((a i).act g).toLinearMap.dualMap (t i) = t i)
    ((d.lift n).fixed (fun z => t z.1) (ht.liftFin n)
      (g := fun z : Σ i, Fin (n i) => (a z.1).labels.rows.get z.2) (numbered _))

theorem Paired.moving (d : Paired Γ f) :
    Known Γ (a := a) (fun i => DualAxis.moving (a i).act) := by
  constructor
  intro β Δ e inc x hx
  let n := fun i => (f (e i)).rows.length
  have k : Inclusion Δ (Δ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let t := fun z : Σ i, Fin (n i) => (f (e z.1)).rows.get z.2
  have ht := numbered (Γ := Δ) (fun i => f (e i))
  have m := d.pull inc
  apply (every (fun i => f (e i)) m.length
    (fun i y => (∀ g, ((a (e i)).act g).toLinearMap.dualMap y = y) → y (x i) = 0)
    (implies ((m.lift n).invariant t ht)
      (m.vanishes k (fun z => x z.1) (hx.liftFin n) t ht))).congr
  exact fun i => congrArg bit (propext ((a (e i)).moving_iff (x i)).symm)
end Local

end Node

end GI.LogSquared.FrameRAM
end
