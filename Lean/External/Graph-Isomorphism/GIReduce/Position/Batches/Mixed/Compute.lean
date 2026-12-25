module

public import GIReduce.Position.Batches.Mixed.Registered

@[expose] public section

/-!
# Computing the next step from the annotated input

Run the annotated programme with the actual job basis. Its trace, after
dropping the annotations, agrees with the earlier semantic programme
using the canonical basis. This is equality of complete replies, so no
assumption about uniqueness of coset presentations is needed.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Node

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module BudgetTest

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ}
  [Group G] [DecidableEq ι] [Field F] [Fintype P] [DecidableEq P]
  [DecidableEq G] [DecidableEq F] [Finite G]
  (N : Node.{u} G ι P F t) (C : N.Cover) (ops : Operations.{u} P F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

abbrev NextWith := ∀ (i : C.p.Index) (q : N.Vector C.p i) (h : N.Valid C.p i q)
    (b : N.Coefficients C.p i q), (N.child C.p i q h b).Result

def defaults : N.BasisAt C := fun i q _ => N.defaultCoefficients C.p i q

variable (next : N.NextWith C)

def nextDefault : N.Next C (N.defaults C) :=
  fun i q h => next i q h (N.defaults C i q h)

def compute : ∀ q : N.Detailed C, Reply C.p N.D N.hc C.covers N.x q.1
  | ⟨.inl ⟨i,.inl q⟩,h⟩ =>
    ULift.up (N.returnChild C.p i q h.valid h.basis (next i q h.valid h.basis))
  | ⟨.inl ⟨i,.inr (.inl q)⟩,_⟩ => ULift.up (N.projectedIntersection C i q)
  | ⟨.inl ⟨_,.inr (.inr q)⟩,_⟩ => ULift.up (N.ambientIntersection q)
  | ⟨.inr q,_⟩ => N.intersection q

theorem compute_eq (q : N.Detailed C) :
    N.compute C next q = extend C.p N.D N.hc C.covers N.x
      (N.dispatch C (N.defaults C) (N.nextDefault C next)) q.1 := by
  rcases q with ⟨⟨i,q|q|q⟩|q,h⟩
  · have he : h.basis = N.defaults C i q h.valid := h.standard
    rw [compute]
    exact (congrArg (fun b => ULift.up (N.returnChild C.p i q h.valid b
      (next i q h.valid b))) he).trans (extend_eq C.p N.D N.hc C.covers N.x
        (N.dispatch C (N.defaults C) (N.nextDefault C next)) ⟨.inl ⟨i,.inl q⟩,h.valid⟩)
  · exact extend_eq C.p N.D N.hc C.covers N.x
      (N.dispatch C (N.defaults C) (N.nextDefault C next)) ⟨.inl ⟨i,.inr (.inl q)⟩,trivial⟩
  · exact extend_eq C.p N.D N.hc C.covers N.x
      (N.dispatch C (N.defaults C) (N.nextDefault C next)) ⟨.inl ⟨i,.inr (.inr q)⟩,trivial⟩
  · exact extend_eq C.p N.D N.hc C.covers N.x
      (N.dispatch C (N.defaults C) (N.nextDefault C next)) ⟨.inr q,trivial⟩

theorem compute_run :
    (N.program C e).run (N.compute C next) =
      N.relaxed C (N.defaults C) (N.nextDefault C next) e := by
  unfold relaxed
  rw [N.R.certified_run]
  exact Annotated.run _ _ (N.compute_eq C next) (N.data C e)

theorem compute_trace :
    ((N.program C e).requests (N.compute C next)).map Sigma.fst =
      ((N.R.certified C.p N.D N.hc C.covers e N.a N.b N.x N.y).requests
        (N.dispatch C (N.defaults C) (N.nextDefault C next))).map Subtype.val := by
  rw [N.R.certified_trace]
  exact Annotated.requests _ _ (N.compute_eq C next) (N.data C e)

variable [Finite F] (ht : 0 < t) (hd : N.degree ≤ 2^t)

def updated : N.Result :=
  N.finish C ops ht hd (N.R.corrections N.D e N.a N.b N.x)
    ((N.program C e).run (N.compute C next))
    ((congrArg answers (N.compute_run C e next)).trans (N.relaxed_exact _ _ _ _ ht))

theorem updated_eq :
    N.updated C ops e next ht hd =
      N.step C ops (N.defaults C) (N.nextDefault C next) e ht hd := by
  unfold updated step
  congr 1
  exact N.compute_run C e next

end GI.Position.Batches.Mixed.Node
