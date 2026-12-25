module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Engine

@[expose] public section

/-!
# Combining the physical branches of a component reduction
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite


open GI.Auxiliary.SingleExponential.Components (Right Left)

namespace Reduction

namespace Delivered

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site}
    {a : ∀ i, Components.Part (w i)} {z y : ∀ i, Result (a i) c}

theorem congr (u : Delivered f Γ w a z) (e : ∀ i, z i = y i) : Delivered f Γ w a y :=
  (funext e : z = y) ▸ u

theorem task (x : ∀ i, (w i).Task c) (e : ∀ i, z i = .task (x i))
    (h : Handles f Γ w x) : Delivered f Γ w a z :=
  fun _ _ done _ _ => done id x e h

theorem right (v : ∀ i, R (a i))
    (b : ∀ i, IndexedBasis (ZMod (w i).j.p) (v i).next.coeff)
    (e : ∀ i, z i = .right (v i) (b i))
    (h : Components.Shrunk Γ (fun i => (a i).q.ambient)
      (fun i => (w i).x.localList) v b) : Delivered f Γ w a z :=
  fun _ _ _ cut _ => cut id v b e h

theorem left (v : ∀ i, L (a i))
    (b : ∀ i, IndexedBasis (ZMod (w i).j.p) (v i).next.coeff)
    (e : ∀ i, z i = .left (v i) (b i))
    (h : Components.Shrunk Γ (fun i => (a i).q.ambient)
      (fun i => (w i).x.localList) v b) : Delivered f Γ w a z :=
  fun _ _ _ _ cut => cut id v b e h

theorem branch (p : α → Prop) (hp : Num Γ (fun i => bit (p i)))
    (yes : Delivered f (Γ.reindex (@Subtype.val α p)) (fun i => w i.val)
      (fun i => a i.val) (fun i => z i.val))
    (no : Delivered f (Γ.reindex (@Subtype.val α fun i => ¬p i)) (fun i => w i.val)
      (fun i => a i.val) (fun i => z i.val)) : Delivered f Γ w a z := by
  intro Q split finish right left
  apply split id p hp
  · let g := @Subtype.val α p
    exact yes (fun e => Q (g ∘ e)) (fun e => split (g ∘ e)) (fun e => finish (g ∘ e))
      (fun e => right (g ∘ e)) (fun e => left (g ∘ e))
  · let g := @Subtype.val α (fun i => ¬p i)
    exact no (fun e => Q (g ∘ e)) (fun e => split (g ∘ e)) (fun e => finish (g ∘ e))
      (fun e => right (g ∘ e)) (fun e => left (g ∘ e))

end Delivered
end Reduction

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
