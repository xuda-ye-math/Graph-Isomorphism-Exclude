module

public import Isomorphism.SingleExponential.Auxiliary.History.Request

@[expose] public section

/-!
# Computing an imposed common equation

The two projection tests are evaluated in sequence. If both succeed,
normalize the target by the inverse identity values on opposite sides
and retain the two ordered lists for the restricted record.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular
attribute [local instance] GI.Auxiliary.Projection.Common.finite

namespace Request.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Request} (h : Request.Visible Γ w t r)
include h

theorem reindex (e : β → α) :
    Request.Visible (Γ.reindex e) (fun j => w (e j)) (fun j => t (e j)) (fun j => r (e j)) :=
  ⟨h.input.reindex e,h.a.reindex e,h.b.reindex e,h.y.reindex e,h.z.reindex e,h.u.reindex e⟩

theorem first : HistoryRAM.Test Γ (fun i => (t i).leftPort) (fun i => (r i).first) :=
  ⟨h.input.left,h.a,h.y⟩

theorem second : HistoryRAM.Test Γ (fun i => (t i).rightPort) (fun i => (r i).second) :=
  ⟨h.input.right,h.b.congr fun i => (turned (t i).first.common (r i).b.list).symm,
    h.z.congr fun i => (unop_vector (t i).first.common (turn (r i).z).val).symm⟩

theorem output {l : ∀ i, (r i).first.Origin} {m : ∀ i, (r i).second.Origin}
    (a : HistoryRAM.Accepted Γ (fun i => (t i).leftPort) (fun i => (r i).first) l)
    (b : HistoryRAM.Accepted Γ (fun i => (t i).rightPort) (fun i => (r i).second) m) :
    Output Γ w t r (fun i => (l i,m i)) := by
  have d := h.input.algebra
  have v := BasisRAM.inverse d (fun i => (l i).unit) a.unit
  have u := BasisRAM.inverse d (fun i => back (m i).unit)
    (b.unit.congr fun i => unop_vector (t i).first.common (m i).unit.val)
  exact ⟨a.lifts,b.lifts,d.mul _ _ (d.mul _ _ u h.u) v⟩

theorem by_solve {out : α → Bits}
    (miss : ∀ {β : Type} (e : β → α) (b : ∀ j, (t (e j)).Bad),
      (∀ j, (r (e j)).solve = .inl (b j)) →
      Probe.Ready (Γ.reindex e) (fun j => w (e j)) (fun j => (t (e j)).ask (b j)) →
      Word (Γ.reindex e) (fun j => out (e j)))
    (hit : ∀ {β : Type} (e : β → α) (v : ∀ j, (r (e j)).Pair),
      (∀ j, (r (e j)).solve = .inr (v j)) →
      Output (Γ.reindex e) (fun j => w (e j)) (fun j => t (e j)) (fun j => r (e j)) v →
      Word (Γ.reindex e) (fun j => out (e j))) : Word Γ out := by
  apply h.first.by_inspect (fun i => (r i).covers)
  · intro β f b hb hy hc
    exact miss f (fun j => .inl (b j))
      (fun j => (r (f j)).left_failed (b j) (hb j))
      ((h.input.route.reindex f).leftQuestion b hy hc).ready
  intro β f l hl a
  have s := h.reindex f
  apply s.second.by_inspect (fun j => (r (f j)).coversRight)
  · intro γ g b hb hy hc
    exact miss (f ∘ g) (fun j => .inr (b j))
      (fun j => (r (f (g j))).right_failed (l (g j)) (hl (g j)) (b j) (hb j))
      ((s.input.route.reindex g).rightQuestion b hy hc).ready
  intro γ g m hm b
  exact hit (f ∘ g) (fun j => (l (g j),m j))
    (fun j => (r (f (g j))).passed (l (g j)) (hl (g j)) (m j) (hm j))
    ((s.reindex g).output (a.reindex g) b)

end Request.Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
