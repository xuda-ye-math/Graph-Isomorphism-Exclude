module

public import Isomorphism.SingleExponential.Auxiliary.Site.Board

@[expose] public section

/-!
# Testing the smaller mask and selecting strict descent

A cyclic space computed from the initial left algebra decides the
mask. The two ordered domains are retained for decoding replies to
any later projection, including projections on a restored history.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open Adaptive TreeWire

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {k : α → ℕ} {d : ∀ i, Forest.Display (w i).x (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}

namespace Visible

variable (h : Visible Γ w)
include h

theorem full_space (v : Shown Γ d r) (u : Shown Γ d (fun i => (r i)ᶜ)) :
    Num Γ (fun i => bit ((division (d i) (r i)).firstSpace (w i).source = ⊤)) := by
  let q := fun i => boardOf (d i) (r i)
  let a := fun i => ((q i).first (q i).initial).2
  have c := (h.board v u).initial.first.cyclic _ h.source
  apply (Elimination.equal_spans (fun i => axes (w i).j.b)
    (fun i => cyclicRows (a i) (w i).source)
    (fun i => (List.finRange (w i).j.n).map (w i).j.b)
    h.space.prime h.space.width c h.space.basis).congr
  intro i
  rw [Side.rows_space,rowSpan_basis]
  rfl

variable (a : DomainWire.Listed Γ d)
    (small : ∀ i l, 12 * (d i).parts.n l ≤ (w i).j.charged.degree)
    (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val))
    (ht : ∀ i, ¬ (d i).parts.block {j i} ≤ scalars (w i).localPair.D.action)

include a hj

theorem selected :
    SetWord Γ (fun i => (Model.select (w i).localPair (w i).x.localList (w i).x.local_top
      (d i).parts (small i) (w i).source (j i) (ht i)).mask) := by
  have b := h.inner a j hj small
  have c := h.outer a j hj small
  have m := h.full_space (show_union h a b)
    (show_union h a (complement (DomainWire.Listed.count a) b))
  apply (Word.iteEq m (Num.const _ 1) c b).congr
  intro i
  dsimp only
  simp only [bit_eq,Model.select,division]
  split <;> rfl

end Visible

namespace Route

abbrev board {w : Site} (z : w.Route) := boardOf z.display z.mask

structure Visible (Γ : Formula.Context α) (w : α → Site) (z : ∀ i, (w i).Route) : Prop where
  input : Site.Visible Γ w
  left : Shown Γ (fun i => (z i).display) (fun i => (z i).mask)
  right : Shown Γ (fun i => (z i).display) (fun i => (z i).maskᶜ)

namespace Visible

variable {z : ∀ i, (w i).Route} (h : Visible Γ w z)
include h

theorem board : ProjectionRAM.Visible Γ (fun i => (z i).board) :=
  h.input.board h.left h.right

theorem reindex (f : β → α) :
    Visible (Γ.reindex f) (fun i => w (f i)) (fun i => z (f i)) :=
  ⟨h.input.reindex f,Shown.reindex h.left f,Shown.reindex h.right f⟩

end Visible
end Route

namespace Prepared

structure Visible (Γ : Formula.Context α) (w : α → Site) (t : ∀ i, (w i).Prepared) : Prop where
  route : Route.Visible Γ w (fun i => (t i).route)
  common : ProjectionRAM.Stable Γ (fun i => (t i).route.board) (fun i => (t i).common)

theorem Visible.reindex {t : ∀ i, (w i).Prepared} (h : Visible Γ w t) (f : β → α) :
    Visible (Γ.reindex f) (fun i => w (f i)) (fun i => t (f i)) :=
  ⟨h.route.reindex f,h.common.reindex f⟩

end Prepared

end GI.RAM.Auxiliary.SingleExponential.Double.Site
