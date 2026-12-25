module

public import Isomorphism.SingleExponential.Auxiliary.History.Round
public import Isomorphism.SingleExponential.Auxiliary.History.ReadRequest
public import GIReduce.Auxiliary.SingleExponential.History.Freeze

@[expose] public section

/-!
# One span intersection

A projection failure goes straight to the original label question.
Otherwise the two computed spans give the new row list and the
two accepted histories give the new lifts and target.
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


namespace Stored

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {t : ∀ i, (w i).Prepared} {C : ∀ i, Subalgebra (ZMod (w i).j.p) (t i).M}
    {u : ∀ i, (t i).History (C i)} (a : Stored Γ w t u) (h : Visible Γ w t)
include h a

omit h in
theorem reindex (e : β → α) :
    Stored (Γ.reindex e) (fun i => w (e i)) (fun i => t (e i)) (fun i => u (e i)) :=
  a.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem cut : Request.Visible Γ w t (fun i => (t i).equation.cut (u i)) :=
  ⟨h,a.second h,a.first h,a.target,a.target,a.target⟩

theorem combine (v : ∀ i, ((t i).equation.cut (u i)).Pair)
    (b : Request.Output Γ w t (fun i => (t i).equation.cut (u i)) v) :
    Stored Γ w t (fun i => (u i).combine (v i).1 (v i).2) :=
  ⟨a.intersection h,b.target,b.first,b.second⟩

end Stored

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
