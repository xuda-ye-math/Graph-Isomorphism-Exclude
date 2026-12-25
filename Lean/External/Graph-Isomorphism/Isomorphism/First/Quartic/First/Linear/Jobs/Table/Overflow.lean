module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Listed

@[expose] public section

/-!
# Exact dispatch after the image scan

When the scan fails the caller keeps the same base, original size
and auxiliary ceiling. The residual service produces a single coset.
Its prescribed final compression is performed here by the caller.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Tables GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {k : ℕ} {r : Rates} {M : ∀ d, 5 ≤ d → PrimitiveService r d k}

namespace Focus

variable {x : Session} (z : Focus x) (hd : 5 ≤ x.d) (U : PrimitiveService x.r x.d k)
    (h : ¬ z.q ≤ x.d)

abbrev price (k : ℕ) := z.p.units x.R z.a x.t k * x.t.measure x.R ^ x.r.operation

abbrev residual (e : z.scan k = none) : Residual x.R x.t k :=
  z.p.residual x.R z.a z.c z.u x.t z.board.bounded (z.board.primitive z.large z.a) h e

theorem valid (h : ¬ z.q ≤ x.d) (e : z.scan k = none) : (z.residual h e).Valid :=
  ⟨z.board.compatible,z.board.small⟩

abbrev dispatch := z.p.dispatch x.R z.a z.c z.u x.t ((by decide : 1 ≤ 5).trans hd)
  z.board.bounded (z.board.primitive z.large z.a) h U

theorem dispatch_eq (h : ¬ z.q ≤ x.d) :
    z.job hd U = .charge (z.price k) (z.dispatch hd U h) := by
  change z.p.resolve x.R z.a z.b z.c x.t _ _ _ U = _
  rw [Layer.resolve,dite_eq_right h,z.found]

theorem listed_eq (h : ¬ z.q ≤ x.d) (l : z.Lifts) (e : z.scan k = some l) :
    z.job hd U = .charge (z.price k) (z.listed ((by decide : 1 ≤ 5).trans hd) l) := by
  rw [z.dispatch_eq hd U h,dispatch,Layer.dispatch]
  split
  · rename_i m hm
    have eq : m = l := Option.some.inj (hm.symm.trans e)
    subst l
    rfl
  · rename_i hn
    exact (Option.some_ne_none _ (e.symm.trans hn)).elim

abbrev remaining (e : z.scan k = none) := U.expand x.R x.t (z.residual h e)

theorem overflow_eq (h : ¬ z.q ≤ x.d) (e : z.scan k = none) :
    z.job hd U = .charge (z.price k)
      ((z.remaining U h e).bind fun y => .done (shrink x.R y)) := by
  rw [z.dispatch_eq hd U h,dispatch,Layer.dispatch]
  split
  · rename_i m hm
    exact (Option.some_ne_none _ (hm.symm.trans e)).elim
  · rfl

theorem overflow_requests (h : ¬ z.q ≤ x.d) (e : z.scan k = none) :
    (z.job hd U).requests x.f = (z.remaining U h e).requests x.f := by
  rw [z.overflow_eq hd U h e,Query.requests,Query.requests_bind,Query.requests,List.append_nil]

theorem overflow_value (h : ¬ z.q ≤ x.d) (e : z.scan k = none) :
    x.result (z.job hd U) = x.reply (shrink x.R ((z.remaining U h e).run x.f)) := by
  rw [Session.result,z.overflow_eq hd U h e,Query.run,Query.run_bind]
  rfl

end Focus

variable {α : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

theorem Selected.enumerated (data : Selected Γ x z) (hd : ∀ i, 5 ≤ (x i).d)
    (U : ∀ i, PrimitiveService (x i).r (x i).d k) (h : ∀ i, ¬ (z i).q ≤ (x i).d)
    (l : ∀ i, (z i).Lifts) (e : ∀ i, (z i).scan k = some (l i))
    (live : Ready Γ x (fun i => (z i).job (hd i) (U i))) :
    Executes Γ x (fun i => (z i).job (hd i) (U i)) := by
  let h₁ := fun i => (by decide : 1 ≤ 5).trans (hd i)
  have eq := fun i => (z i).listed_eq (hd i) (U i) (h i) (l i) (e i)
  have port := live.restrict (fun i => (x i).used ((z i).listed (h₁ i) (l i))) (by
    intro i w hw
    dsimp only
    rw [eq i]
    exact hw)
  have call := data.listed h₁ l (data.lifts hd k l e) port
  apply Plays.congr call
  · intro i
    dsimp only
    rw [eq i]
    rfl
  · intro i
    dsimp only
    rw [eq i]
    rfl

end GI.Quartic.TableRAM

