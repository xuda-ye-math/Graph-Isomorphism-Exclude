module

public import GIReduce.Bound.Ordinary.Elementary.Resolve

@[expose] public section

/-!
# Cost and module order under top substitution

Top calls may trigger several ordinary requests, none carrying a
vector charge. Each genuine local question is preserved exactly
once with the same charge. These bounds do not depend on the
accuracy of the resolver.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Tables
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d a b k : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {c q : Rules} {r : Rates} {u v : Monomial}

def Priced (A : Principal F hd q k) (f : Active.Answers F hd q k) (u v : Monomial) : Prop :=
  ∀ x t y, (A x t y).localCost (Active.old f) ≤ u.eval (Scales.mk d).F j.measure ∧
    ((A x t y).requests (Active.old f)).length ≤ v.eval (Scales.mk d).P j.measure

def work (a : ℕ) (r : Rates) (u : Monomial) := Available.simpleWork a r u

def calls (r : Rates) (v : Monomial) := Available.simpleCalls r v

variable (he : F.Exact) (s : Matching.Kit c q r j a b)
    (aut : Simple.ExceptionalAut.{0} d a) (A : Principal F hd q k)
    (x : Call F hd k) (t : Top x) (f : Active.Answers F hd q k)

theorem top_priced (hA : Priced A f u v) :
    (onTop he s aut A x t).localCost f ≤ (work a r u).eval (Scales.mk d).F j.measure ∧
    ((onTop he s aut A x t).requests f).length ≤ (calls r v).eval (Scales.mk d).P j.measure := by
  rw [onTop,Query.reindex_cost,Query.reindex_requests,List.length_map]
  exact Available.simple_priced _ _ _ _ _ _ _ _ _ (Active.old f) s.priced (hA x t)

theorem branch_priced (hA : Priced A f u v) (w : Branch x.request.task F) :
    (branch he s aut A x w).localCost f ≤ (work a r u).eval (Scales.mk d).F j.measure ∧
    ((branch he s aut A x w).requests f).length ≤ (calls r v).eval (Scales.mk d).P j.measure := by
  have h : 1 ≤ (calls r v).eval (Scales.mk d).P j.measure :=
    (calls r v).pos (Scales.mk d).P_pos ((by decide : 0 < 16).trans_le j.min_measure)
  cases w with
  | top t => exact top_priced he s aut A x t f hA
  | active z ha => cases z <;> exact ⟨Nat.zero_le _,h⟩

theorem resolve_priced (hA : Priced A f u v) (y : Ticket F hd q k) :
    (resolve he s aut A y).localCost f ≤ (work a r u).eval (Scales.mk d).F j.measure ∧
    ((resolve he s aut A y).requests f).length ≤ (calls r v).eval (Scales.mk d).P j.measure := by
  cases y with
  | ordinary u => exact ⟨Nat.zero_le _,
      (calls r v).pos (Scales.mk d).P_pos ((by decide : 0 < 16).trans_le j.min_measure)⟩
  | vector z => exact branch_priced he s aut A z f hA _

theorem branch_product (w : Branch x.request.task F) :
    (((branch he s aut A x w).requests f).map Active.order).prod ≤ x.order := by
  cases w with
  | top t =>
    erw [branch,onTop,Query.reindex_requests,List.map_map]
    simpa [Function.comp_def,Active.order,Call.order] using
      (Nat.succ_le_of_lt (Nat.card_pos (α := x.request.task.leaf.frame.V)))
  | active z ha =>
    cases z <;> simp only [branch,Query.request,Query.requests,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,Active.order,Nat.mul_one,le_refl]

theorem resolve_product (y : Ticket F hd q k) :
    (((resolve he s aut A y).requests f).map Active.order).prod ≤ y.order := by
  cases y with
  | ordinary u => exact le_refl _
  | vector z => exact branch_product he s aut A z f _

theorem sub_product {α : Type} (p : Tree F hd q k α) :
    (((p.substitute (resolve he s aut A)).requests f).map Active.order).prod ≤
      ((p.requests (Query.induced (resolve he s aut A) f)).map order).prod := by
  rw [Query.requests_substitute]
  induction p.requests (Query.induced (resolve he s aut A) f) with
  | nil => exact le_refl _
  | cons y l ih =>
    rw [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
    exact Nat.mul_le_mul (resolve_product he s aut A f y) ih

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
