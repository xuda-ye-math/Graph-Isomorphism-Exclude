module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEncode

@[expose] public section

/-! # Reconstructing a permutation from the two lists of numeric labels -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
namespace Board
variable {α : Type} {Γ : Formula.Context α} {q : α → Board}

theorem rearTable (h : Read Γ q) (x : ∀ i, (q i).s.P)
    (hx : Word Γ (fun i => Codec.nat.list.put (addresses (q i).s.order
      ((q i).s.place (x i))))) :
    Scan.Table Γ (fun i => (q i).s.act (x i)) := by
  apply h.directory.read.action (fun i => (q i).s.place (x i))
  refine ⟨?_,?_⟩
  · let n := fun i => (q i).s.sites.rows.length
    let j := RegularOrder.atIndex (fun i => (q i).s.order)
    let a := fun z : Σ i, Fin (n i) => ((q z.1).s.atSite (j z)).space
    let g : ∀ z, (a z).G := fun z => ((q z.1).s.place (x z.1)).1 (j z)
    have hg : Label (Γ.bindFin n) (a := a) g :=
      mapped (fun i => (q i).s.sites.rows) (fun i u => Roster.rank ((q i).s.labels u)
        (((q i).s.place (x i)).1 u)) hx
    have d : Local.Read (Γ.bindFin n) a := (h.back.access (Δ := Γ.bindFin n) (e := Sigma.fst)
      ⟨some,fun _ _ => rfl⟩ j ((Num.finIndex Γ n).congr fun _ => (Roster.rank_at _ _).symm)).toRead
    exact d.regular g hg
  apply (Num.const _ 0).congr
  intro z
  have zero (y : Unit) : Roster.rank (q z.1).s.order.tail y = 0 :=
    Nat.le_zero.mp (Nat.le_of_lt_succ ((Roster.position (q z.1).s.order.tail y).isLt.trans_le
      (singleton (q z.1).s.order).le))
  exact (zero _).symm

structure Labelled (Γ : Formula.Context α) {q : α → Board} (x : ∀ i, (q i).G) : Prop where
  passive : Word Γ (fun i => Codec.nat.list.put (addresses (q i).s.order
    ((q i).s.place (x i).1)))
  active : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (q (e i)).d.I, Num Δ (fun i => Roster.rank (q (e i)).d.sites (j i)) →
    Num Δ (fun i => Roster.rank ((q (e i)).d.labels (j i)) ((x (e i)).2 (j i)))

theorem layout (h : Read Γ q) {x : ∀ i, (q i).G} (k : Labelled Γ x) :
    Scan.Table Γ (fun i => (q i).play (x i)) := by
  apply h.order.action (fun i => (q i).map (x i))
  refine ⟨?_,?_⟩
  · let n := fun i => (q i).d.sites.rows.length
    let j := RegularOrder.atIndex (fun i => (q i).target)
    have e : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
    have idx := numbered (Γ := Γ) (fun i => (q i).d.sites)
    exact (h.front.access e j idx).toRead.regular
      (fun z => (x z.1).2 (j z)) (k.active e j idx)
  let n := fun i => (q i).target.tail.rows.length
  let y := fun z : Σ i, Fin (n i) => (q z.1).target.tail.rows.get z.2
  have t : Num (Γ.bindFin n) (fun z => (y z).val) :=
    (numbered (Γ := Γ) (fun i => (q i).target.tail)).congr fun z => serial_rank _ _
  apply (((rearTable h (fun i => (x i).1) k.passive).liftFin n).apply (j := y) t).congr
  exact fun z => (serial_rank _ _).symm
end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
