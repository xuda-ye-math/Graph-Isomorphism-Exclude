module

public import Isomorphism.LogSquared.FrameRAM.LocalSiteGraded
public import Isomorphism.LogSquared.FrameRAM.LocalGroupActual

@[expose] public section

/-! # The distinct matrix image and its effective labels -/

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
open DualAxis GI.Service
variable {r W u : α → ℕ} {v : α → Node} {l : ∀ i, List (v i).v.P.I}
  {m : ∀ i, (v i).Model} {t : ∀ i, Inventory (v i).profile (r i) (W i) (u i)}
variable {j : ∀ i, Fin (l i).length}

namespace Inventory
variable {v : Node} {r W u : ℕ} (b : Inventory v.profile r W u) (i : v.v.P.I)

def imageSpace := (b.gradedSpace i).actual

abbrev toImage : v.H →* (b.imageSpace i).G :=
  (b.graded i).τ.rangeRestrict.comp (v.labels i).rangeRestrict

theorem imageOnto : Function.Surjective (b.toImage i) :=
  (b.graded i).τ.rangeRestrict_surjective.comp (v.labels i).rangeRestrict_surjective

end Inventory

namespace Loaded
variable (h : Loaded Γ l m t) (hj : Num Γ (fun i => (j i).val)) (d : Data Γ v)
  (fund : Allowance Γ r W)
include h hj d fund

theorem imageAt :
    Paired Γ (a := fun i => (t i).imageSpace ((l i).get (j i)))
      (fun i => (t i).forms ((l i).get (j i))) :=
  (h.gradedAt hj d fund).actual

theorem imageLabel (y : ∀ i, (v i).H)
    (hy : Scan.Table Γ (fun i => (v i).act (y i))) :
    Label Γ (a := fun i => (t i).imageSpace ((l i).get (j i)))
      (fun i => (t i).toImage ((l i).get (j i)) (y i)) := by
  apply (h.gradedAt hj d fund).toRead.inRange
  let n := fun i => ((t i).localSpace ((l i).get (j i))).order
  let b := fun i => ((t i).front ((l i).get (j i))).space
  let c := fun i => (t i).localSpace ((l i).get (j i))
  let g := fun i => ((v i).labels ((l i).get (j i))).rangeRestrict (y i)
  have q := h.appears hj d
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have he := (q.pull inc).forget ((h.current hj).toRead.lift n)
    (fun z => (c z.1).labels.rows.get z.2) (numbered _)
  apply row (L := fun i => (c i).labels) (b := g) (h.projectedChart hj d).order
  apply (bit_eq_num ((h.atLabel hj y hy).liftFin n) he).congr
  intro z
  let q := ((v z.1).labels ((l z.1).get (j z.1))).range
  let r : q → ℕ := Roster.rank (b z.1).labels ∘ q.subtype
  have hi : Function.Injective r := (Roster.rank_inj (b z.1).labels).comp q.subtype_injective
  let u : q := g z.1
  let w : q := (c z.1).labels.rows.get z.2
  exact congrArg bit (propext (show r u = r w ↔ u = w from hi.eq_iff))
end Loaded
end Local

end Node

end GI.LogSquared.FrameRAM
end
