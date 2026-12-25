module

public import Isomorphism.LogSquared.FrameRAM.LocalLoaded

@[expose] public section

/-! # Local reads are stable under restriction of a context -/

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

namespace Loaded
variable {β : Type} {Δ : Formula.Context β} {e : β → α}

def extend {γ : Type} {Ξ : Formula.Context γ} {k : γ → β}
    (inc : Inclusion Γ Δ e) (w : Inclusion Δ Ξ k) : Inclusion Γ Ξ (e ∘ k) :=
  ⟨w.port ∘ inc.port,fun j i => (w.value (inc.port j) i).trans (inc.value j (k i))⟩

theorem pull (d : Loaded Γ (v := v) l m t) (inc : Inclusion Γ Δ e) :
    Loaded Δ (v := v ∘ e) (r := r ∘ e) (W := W ∘ e) (u := u ∘ e)
      (fun i => l (e i)) (fun i => m (e i)) (fun i => t (e i)) := by
  refine ⟨?_,?_,⟨d.pool.count.weaken inc,?_⟩,?_⟩
  · intro γ Ξ k w
    exact d.front (extend inc w)
  · intro γ Ξ k w
    exact d.label (extend inc w)
  · intro γ Ξ k w
    exact d.pool.atIndex (extend inc w)
  · intro γ Ξ k w
    exact d.back (extend inc w)

theorem pad {a : α → Node} {p : ∀ i, (a i).Model} {j : ∀ i, Trail (v i) (a i)}
    (ok : ∀ i, (j i).Aligned (m i) (p i)) (g : ∀ i, (a (e i)).Universe)
    (hg : Scan.Table Δ (fun i => (p (e i)).perm (g i))) :
    Scan.Table Δ (fun i => (m (e i)).perm ((j (e i)).pad (g i))) :=
  Word.congr hg fun i => Trail.sameCode (j (e i)).degree (ok (e i) (g i))
end Loaded
end Local

end Node

end GI.LogSquared.FrameRAM
end
