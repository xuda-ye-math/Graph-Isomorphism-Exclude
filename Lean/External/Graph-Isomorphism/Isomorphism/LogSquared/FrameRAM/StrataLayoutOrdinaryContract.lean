module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryColumn
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupBill

@[expose] public section

/-! # Ordinary subspace transport suffices for every reachable cyclic question -/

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
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module

namespace Ordinary

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}

theorem Read.pull (h : Read Γ d) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Read Δ (s := s ∘ e) (fun i => d (e i)) := by
  refine ⟨h.src.pull inc,h.left.pull inc,h.right.pull inc,?_⟩
  intro γ Ω f k
  exact h.move (Loaded.extend inc k)

def Service : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → Session} {t : ∀ i, Ordinary (u i)},
    Read Δ t → Session.Bill Δ u (fun i => (t i).price) (fun i => (t i).hit)

end Ordinary

namespace Comparison
variable {α : Type} {Γ : Formula.Context α} {t : α → Comparison}

theorem Ready.ordinary (h : Ready Γ t) (pos : ∀ i, 0 < (t i).m) :
    Ordinary.Read Γ (s := fun i => (t i).source) (fun i => (t i).reduce (pos i)) := by
  let j := fun i => (t i).first (pos i)
  have hj : Num Γ (fun i => (j i).val) := Num.const _ 0
  refine ⟨⟨h.joint,h.data.seeds,h.size⟩,
    Node.Column.endpointRead h.data j hj _ h.data.left,
    Node.Column.endpointRead h.data j hj _ h.data.right,?_⟩
  intro β Δ e inc g x hg hx
  have z := ((Node.Column.hostRead h.data j hj).pull inc).embed
  let u := fun i => Node.Column.host (t (e i)).node (j (e i))
  exact z.back (fun i => (u i).injective)
    (fun i => ((t (e i)).reduce (pos (e i))).ρ.act (g i) (x i))
    (h.data.move inc g (fun i => (u i).embed (x i)) hg (z.apply x hx))

theorem kernel (solve : Ordinary.Service) : Kernel := by
  intro α Γ t h c w N U hn allow bound pos f
  have r := (solve (h.ordinary pos)).run hn allow
    (fun i => ((t i).bound_price (pos i) (h.thin i)).trans (bound i)) f
  apply Paid.widen (Response.change r (fun i => (t i).equivalent (pos i) (h.thin i)))
  exact fun i => (t i).bound_price (pos i) (h.thin i)

end Comparison
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
