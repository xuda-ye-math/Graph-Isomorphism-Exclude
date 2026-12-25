module

public import GIReduce.Position.Budget.VectorAllowed

@[expose] public section

/-!
# Correctness and counts on the restricted interface

An extension of the answer function to unreachable queries is used
only in proofs. The program asks only certified questions.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open Coupling

open Tables GI.FiniteAlgebra.Transport Module BudgetTest

variable {G X L P : Type} {ι F V C : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group L] [Field F] [AddCommGroup V] [Module F V] [Ring C]
  [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {A : Layout G X ι} {η : L →* A.ambient} {t : ℕ} (R : Presentation A η P t)
  (p : Roster ((subsets A.action).comap η)) (D : Context F A.ambient V C)
  (hc : A.LocalCommutes D)
  (cover : ∀ I : Finset X, I.Nonempty → I.card ≤ t → ∃ B ∈ p.points, I ⊆ B)
  [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F]
  {c k m n : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
  (e : Basis (Fin k) (ZMod c) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (x y : V) [Finite G] [Finite L]
  (ℓ : X → ℕ) (hℓ : ∀ u, Nat.card (A.locals (A.color u)) ≤ 2^ℓ u)

open GI.FiniteAlgebra

omit [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] in
theorem reply_exists (q : Question p D x) : Nonempty (Reply p D hc cover x y q) := by
  rcases q with ⟨i,j,q|q|q|q⟩|q
  · exact D.spanReply_exists _ _ _ _
  · exact (Child.over_exists (A.projection η p i) q).map ULift.up
  · exact q.reply_exists.map ULift.up
  · exact q.reply_exists.map ULift.up
  · exact q.reply_exists

abbrev Service := ∀ q : Subtype (Allowed p D x), Reply p D hc cover x y q.val

variable (f : Service p D hc cover x y)

def extend (q : Question p D x) : Reply p D hc cover x y q := by
  classical
  exact if h : Allowed p D x q then f ⟨q,h⟩ else Classical.choice (reply_exists p D hc cover x y q)

omit [DecidableEq G] [DecidableEq F] in
theorem extend_eq (q : Subtype (Allowed p D x)) : f q = extend p D hc cover x y f q.val := by
  rw [extend,dite_eq_left q.property]

theorem certified_run : (certified R p D hc cover e a b x y ℓ hℓ).run f =
    (relax R p D hc cover e a b x y ℓ hℓ).run (extend p D hc cover x y f) :=
  Only.narrow_run _ _ (extend_eq p D hc cover x y f) _

theorem certified_trace : ((certified R p D hc cover e a b x y ℓ hℓ).requests f).map Subtype.val =
    (relax R p D hc cover e a b x y ℓ hℓ).requests (extend p D hc cover x y f) :=
  Only.narrow_requests _ _ (extend_eq p D hc cover x y f) _

variable (hB : ∀ B ∈ p.points, B.Nonempty) (hp : 0 < t)

include hB hp in
theorem certified_exact :
    answers ((certified R p D hc cover e a b x y ℓ hℓ).run f) =
      (A.batchFamily η p D hc t cover).relaxed x y (R.corrections D e a b x) η := by
  rw [certified_run]
  exact relax_exact R p D hc cover e a b x y ℓ hℓ _ hB hp

include hB hp in
theorem certified_restore [Finite F] [DecidableEq L] (hd : Fintype.card X ≤ 2^t) :
    match (certified R p D hc cover e a b x y ℓ hℓ).run f with
    | none => mixedSet (D.action.comap η) C x y = ∅
    | some q => Family.Verified x y η (R.domain.restrict η R.injective) R.positions b a D t q := by
  rw [certified_run]
  exact restore R p D hc cover e a b x y ℓ hℓ _ hB hp hd

variable (sc : Scales) (hd : ∀ B ∈ p.points, Nat.card B ≤ sc.d^10) (ht : t ≤ 100000*sc.r^2)

include hd ht in
theorem certified_children {k : ℕ} (h : ∀ B ∈ p.points, Presentation.calls sc B.card ≤ k) :
    (((certified R p D hc cover e a b x y ℓ hℓ).requests f).filterMap (recursive p D x ∘ Subtype.val)).length ≤
      p.points.length^2*k := by
  have he := relax_children R p D hc cover e a b x y ℓ hℓ (extend p D hc cover x y f) sc hd ht h
  erw [← certified_trace R p D hc cover e a b x y ℓ hℓ f,List.filterMap_map] at he
  exact he

include hd ht in
theorem certified_count {k : ℕ} (h : ∀ B ∈ p.points, Presentation.combined sc B ℓ ≤ k) :
    ((certified R p D hc cover e a b x y ℓ hℓ).requests f).length ≤ p.points.length^2*k + 2^(20*Fintype.card X+7) := by
  have he := relax_count R p D hc cover e a b x y ℓ hℓ (extend p D hc cover x y f) sc hd ht h
  rw [← certified_trace R p D hc cover e a b x y ℓ hℓ f,List.length_map] at he
  exact he

end GI.Position.Batches.Mixed.Vector
