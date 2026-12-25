module

public import Isomorphism.SingleExponential.Auxiliary.Components.Side
public import Isomorphism.SingleExponential.Auxiliary.Layers.Filter

@[expose] public section

/-!
# A comparison either exits or narrows one family

Consumers can branch only on physically available tests. At each
leaf they receive a dispatchable task or all the changed coordinates
of the selected side. This works also on empty subfamilies.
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

abbrev R {w : Site} (a : Components.Part w) := Right a.q.P a.q.R a.q.x.val a.q.y.val
abbrev L {w : Site} (a : Components.Part w) := Left a.q.P a.q.R a.q.x.val a.q.y.val

inductive Result {w : Site} (a : Components.Part w) (c : ℕ)
  | task (z : w.Task c)
  | right (v : R a) (b : IndexedBasis (ZMod w.j.p) v.next.coeff)
  | left (v : L a) (b : IndexedBasis (ZMod w.j.p) v.next.coeff)

def Delivered {α : Type} {c : ℕ} (f : Components.entries.Steps c) (Γ : Context α)
    (w : α → Site) (a : ∀ i, Components.Part (w i)) (z : ∀ i, Result (a i) c) : Prop :=
  ∀ Q : ∀ {β : Type}, (β → α) → Prop,
    (∀ {β : Type} (g : β → α) (p : β → Prop), Num (Γ.reindex g) (fun i => bit (p i)) →
      Q (g ∘ (@Subtype.val β p)) → Q (g ∘ (@Subtype.val β fun i => ¬p i)) → Q g) →
    (∀ {β : Type} (g : β → α) (x : ∀ i, (w (g i)).Task c),
      (∀ i, z (g i) = .task (x i)) → Handles f (Γ.reindex g) (w ∘ g) x → Q g) →
    (∀ {β : Type} (g : β → α) (v : ∀ i, R (a (g i)))
      (b : ∀ i, IndexedBasis (ZMod (w (g i)).j.p) (v i).next.coeff),
      (∀ i, z (g i) = .right (v i) (b i)) →
      Components.Shrunk (Γ.reindex g) (fun i => (a (g i)).q.ambient)
        (fun i => (w (g i)).x.localList) v b → Q g) →
    (∀ {β : Type} (g : β → α) (v : ∀ i, L (a (g i)))
      (b : ∀ i, IndexedBasis (ZMod (w (g i)).j.p) (v i).next.coeff),
      (∀ i, z (g i) = .left (v i) (b i)) →
      Components.Shrunk (Γ.reindex g) (fun i => (a (g i)).q.ambient)
        (fun i => (w (g i)).x.localList) v b → Q g) →
    Q id

abbrev Engine (c : ℕ) :=
  ∀ (w : Site) (_ : Displayed w.x) (a : Components.Part w),
    a.q.dimension < w.j.dimension → a.q.aBasis.1 < w.j.dimension →
    a.q.bBasis.1 < w.j.dimension → a.q.goal ≠ Set.univ → a.q.individual → Result a c

def Engine.Renders {c : ℕ} (E : Engine c) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {f : Components.entries.Steps c} (a : ∀ i, Components.Part (w i))
    (hs : ∀ i, (a i).q.dimension < (w i).j.dimension)
    (ha : ∀ i, (a i).q.aBasis.1 < (w i).j.dimension)
    (hb : ∀ i, (a i).q.bBasis.1 < (w i).j.dimension)
    (e : ∀ i, (a i).q.goal ≠ Set.univ) (v : ∀ i, (a i).q.individual),
    Input f Γ w d → Components.View Γ (fun i => (a i).q) →
    Delivered f Γ w a (fun i => E (w i) (d i) (a i) (hs i) (ha i) (hb i) (e i) (v i))

end Reduction

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
