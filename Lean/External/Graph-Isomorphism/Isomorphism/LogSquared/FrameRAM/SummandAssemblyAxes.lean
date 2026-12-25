module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyLift

@[expose] public section

/-! # Flatten the supported columns without losing the label of the original summand -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
theorem «over» {X : α → Type} {n : α → ℕ}
    (r : ∀ i, CoverTable (X i)) (f : ∀ i, X i → Perm (n i))
    (size : Num Γ (fun i => (r i).rows.length))
    (k : ∀ (b : α → ℕ) (g : ∀ z : Σ i, Fin (b i), X z.1),
      Num (Γ.bindFin b) (fun z => Roster.rank (r z.1) (g z)) →
      Scan.Table (Γ.bindFin b) (fun z => f z.1 (g z))) :
    PermList Γ (fun i => (r i).rows.map (f i)) := by
  let t := fun i => (r i).rows.length
  have e := k t (fun z => (r z.1).rows.get z.2)
    ((Num.finIndex Γ t).congr fun z => (Roster.rank_at (r z.1) z.2).symm)
  exact Atom.Probe.mapTables (Γ := Γ) (n := n) (l := fun i => (r i).rows) f size e

theorem blocks {X : α → Type} {n : α → ℕ}
    (r : ∀ i, CoverTable (X i)) (f : ∀ i, X i → List (Perm (n i)))
    (size : Num Γ (fun i => (r i).rows.length))
    (k : ∀ (b : α → ℕ) (g : ∀ z : Σ i, Fin (b i), X z.1),
      Num (Γ.bindFin b) (fun z => Roster.rank (r z.1) (g z)) →
      PermList (Γ.bindFin b) (fun z => f z.1 (g z))) :
    PermList Γ (fun i => (r i).rows.flatMap (f i)) := by
  let t := fun i => (r i).rows.length
  have e := k t (fun z => (r z.1).rows.get z.2)
    ((Num.finIndex Γ t).congr fun z => (Roster.rank_at (r z.1) z.2).symm)
  exact Atom.Probe.collect (Γ := Γ) (n := n) (l := fun i => (r i).rows) f size e

namespace Read
variable {a : α → Assembly} (h : Read Γ a)
include h

theorem oneAxis (j : ∀ i, (a i).s.live) (g : ∀ i, (a i).T (j i))
    (hj : Num Γ (fun i => Roster.rank (a i).s.order (j i)))
    (hg : Num Γ (fun i => Roster.rank (labels a i (j i)) (g i))) :
    Scan.Table Γ (fun i => (a i).firstColumn (j i) (g i)) := by
  let x := fun i => (a i).lift (j i) (g i)
  let y : ∀ i, (a i).G := fun i => (Pi.mulSingle (j i) (g i),1)
  have w := h.join x y (h.old j g hj hg) (h.axis j g hj hg)
  exact Word.congr w (fun _ => rfl)

theorem allAt (j : ∀ i, (a i).s.live)
    (hj : Num Γ (fun i => Roster.rank (a i).s.order (j i))) :
    PermList Γ (fun i => (labels a i (j i)).rows.map ((a i).firstColumn (j i))) :=
  «over» (X := fun i => ↥((a i).T (j i))) (n := fun i => (a i).degree)
    (fun i => labels a i (j i)) (fun i => (a i).firstColumn (j i)) (h.localRead j hj).total
    (fun b g hg => (h.extend b).oneAxis (fun z => j z.1) g (hj.liftFin b) hg)

theorem first : PermList Γ (fun i => (a i).s.order.rows.flatMap
    fun j => (labels a i j).rows.map ((a i).firstColumn j)) :=
  blocks (X := fun i => (a i).s.live) (n := fun i => (a i).degree) (sites a)
    (fun i j => (labels a i j).rows.map ((a i).firstColumn j)) h.count
    (fun b j hj => (h.extend b).allAt j hj)

end Read
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
