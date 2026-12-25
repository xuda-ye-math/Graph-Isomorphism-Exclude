module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Route
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Parsed

@[expose] public section

/-!
# Visible independent motion

The outer permutation is read only on active small positions. The
words supplied at the orbit representatives and the stationary large
positions need not fix the entire label.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM ChiefScan.Layers
open scoped Classical

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

set_option maxHeartbeats 1100000

variable {α : Type} {d : α → ℕ} (Γ : Context α) (z : ∀ i, Point (d i))
    [∀ i, Nontrivial (z i).M.V] (r : ∀ i, (z i).Row)
    (w : ∀ i, ((z i).atom (r i)).table.AmbientAt)
    (h : ∀ i, ((z i).atom (r i)).Routing (w i))

def SmallWords : Prop :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, ((z (e i)).atom (r (e i))).Small,
      Active Δ (fun i => z (e i)) (fun i => (a i).val) →
      Scan.Table Δ (fun i => (z (e i)).u ((h (e i)).small (a i)).val)

def BigWords : Prop :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, ((z (e i)).atom (r (e i))).Big,
      Active Δ (fun i => z (e i)) (fun i => (a i).val) →
      Scan.Table Δ (fun i => (z (e i)).u ((h (e i)).big (a i)).val)

def SmallSources : Prop :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, ((z (e i)).atom (r (e i))).Small,
      Active Δ (fun i => z (e i)) (fun i => (a i).val) →
      Active Δ (fun i => z (e i)) (fun i =>
        (((z (e i)).atom (r (e i))).source (w (e i)) (a i)).val)

structure VisibleRouting : Prop where
  small : SmallWords Γ z r w h
  big : BigWords Γ z r w h
  source : SmallSources Γ z r w

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

end
