module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutFibres
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutMoves
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutConcatenate
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblySingle

@[expose] public section

/-! # Evaluating an isolated active coordinate with passive identity -/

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
namespace Read
variable {α : Type} {Γ : Formula.Context α} {q : α → Board}
variable (h : Read Γ q)
include h

theorem single (j : ∀ i, (q i).d.I) (x : ∀ i, (q i).d.A (j i))
    (hj : Num Γ (fun i => Roster.rank (q i).d.sites (j i)))
    (hx : Num Γ (fun i => Roster.rank ((q i).d.labels (j i)) (x i))) :
    Labelled Γ (q := q) (fun i => (1,Pi.mulSingle (j i) (x i))) := by
  constructor
  · let n := fun i => (q i).s.sites.rows.length
    apply addressWord (fun i => (q i).s.sites.rows)
      (fun i k => Roster.rank ((q i).s.labels k) (((q i).s.place 1).1 k)) h.back.count
    have w := h.directory.one (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
      (fun z => z.2) (Num.finIndex Γ n)
    apply w.congr
    intro z
    rw [map_one]
    rfl
  intro β Δ e inc k hk
  have b := (h.front.access inc k hk).toRead.one
  exact ((hj.weaken inc).iteEq hk (hx.weaken inc) b).congr
    fun i => Node.Summand.Assembly.Indexed.here (q (e i)).d.sites (q (e i)).d.labels
      (j (e i)) (k i) (x (e i))

end Read
end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
