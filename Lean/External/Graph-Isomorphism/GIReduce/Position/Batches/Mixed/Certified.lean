module

public import GIReduce.Position.Batches.Mixed.Child

@[expose] public section

/-!
# Correctness of the restricted service interface

The driver asks only questions satisfying the inherited condition.
For the proof, extend replies arbitrarily at all other questions.
The extension never occurs in the restricted query.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Tables GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module BudgetTest Coupling

variable {G X L P : Type} {ι F V C : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group L] [Field F] [AddCommGroup V] [Module F V] [Ring C]
  [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {A : Layout G X ι} {η : L →* A.ambient} {t : ℕ} (R : Presentation A η P t)
  (p : Roster ((subsets A.action).comap η)) (D : Context F A.ambient V C)
  (hc : A.LocalCommutes D)
  (cover : ∀ I : Finset X, I.Nonempty → I.card ≤ t → ∃ B ∈ p.points, I ⊆ B)
  [Finite G] [Finite L] (x y : V)

theorem reply_exists (q : Question p D x) : Nonempty (Reply p D hc cover x q) := by
  rcases q with ⟨i,q|q|q⟩|q
  · exact (Child.over_exists (A.projection η p i) q).map ULift.up
  · exact q.reply_exists.map ULift.up
  · exact q.reply_exists.map ULift.up
  · exact q.reply_exists

abbrev Service := ∀ q : Subtype (Allowed p D x), Reply p D hc cover x q.val

variable (f : Service p D hc cover x)

def extend (q : Question p D x) : Reply p D hc cover x q := by
  classical
  exact if h : Allowed p D x q then f ⟨q,h⟩ else Classical.choice (reply_exists p D hc cover x q)

theorem extend_eq (q : Subtype (Allowed p D x)) : f q = extend p D hc cover x f q.val := by
  rw [extend,dite_eq_left q.property]

namespace Presentation

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F]
  {c k m n : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
  (e : Basis (Fin k) (ZMod c) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (hB : ∀ B ∈ p.points, B.Nonempty) (hp : 0 < t)

theorem certified_run : (R.certified p D hc cover e a b x y).run f =
    (R.relax p D hc cover e a b x y).run (extend p D hc cover x f) :=
  Only.narrow_run _ _ (extend_eq p D hc cover x f) _

theorem certified_trace : ((R.certified p D hc cover e a b x y).requests f).map Subtype.val =
    (R.relax p D hc cover e a b x y).requests (extend p D hc cover x f) :=
  Only.narrow_requests _ _ (extend_eq p D hc cover x f) _

include hB hp in
theorem certified_exact :
    answers ((R.certified p D hc cover e a b x y).run f) =
      (A.batchFamily η p D hc t cover).relaxed x y (R.corrections D e a b x) η := by
  rw [certified_run]
  exact R.relax_exact p D hc cover e a b x y _ hB hp

theorem certified_children {k : ℕ} (h : ∀ B ∈ p.points, children B.card t ≤ k) :
    (((R.certified p D hc cover e a b x y).requests f).filterMap
      (recursive p D x ∘ Subtype.val)).length ≤ p.points.length^2*k := by
  have H := R.relax_children p D hc cover e a b x y (extend p D hc cover x f) h
  erw [← R.certified_trace p D hc cover x y f e a b,List.filterMap_map] at H
  exact H

theorem certified_count {k : ℕ} (h : ∀ B ∈ p.points, requests B.card t ≤ k) :
    ((R.certified p D hc cover e a b x y).requests f).length ≤
      p.points.length^2*k + 2^(20*Fintype.card X+7) := by
  have H := R.relax_count p D hc cover e a b x y (extend p D hc cover x f) h
  erw [← R.certified_trace p D hc cover x y f e a b,List.length_map] at H
  exact H

include hB hp in
theorem certified_restore [Finite F] [DecidableEq L] (hd : Fintype.card X ≤ 2^t) :
    match (R.certified p D hc cover e a b x y).run f with
    | none => mixedSet (D.action.comap η) C x y = ∅
    | some q => Family.Verified x y η (R.domain.restrict η R.injective) R.positions b a D t q := by
  rw [certified_run]
  exact R.restore p D hc cover e a b x y _ hB hp hd

end Presentation
end GI.Position.Batches.Mixed
