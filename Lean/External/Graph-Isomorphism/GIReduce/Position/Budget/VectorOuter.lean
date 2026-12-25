module

public import GIReduce.Position.Budget.Grid

@[expose] public section

/-!
# Solving the batch table for vectors

The outer table is solved on the parent position domain. The table
entries themselves use the auxiliary transporter and three-coordinate
product. The recursive bound charges only batches actually listed.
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

abbrev Question := (Σ i, Tagged p D x i) ⊕ Pair L

abbrev Reply := Both (Answers p D hc cover x y) (Pair.Reply (H := L))

def recursive (q : Question p D x) : Option (Σ i, VectorQuestion p D x i) :=
  q.getLeft?.bind (Grid.collect (pick p D x))

def relax : Query (Reply p D hc cover x y) (Tables.Subset.Result L) :=
  link (saved R p D hc cover e a b x y ℓ hℓ) (Family.outerSolver η p R.positionsDomain R.actual R.actual_top).run

variable (f : ∀ q, Reply p D hc cover x y q) (hB : ∀ B ∈ p.points, B.Nonempty) (hp : 0 < t)

theorem relax_short : Short ((relax R p D hc cover e a b x y ℓ hℓ).run f) := by
  rw [relax,link_run]
  exact Family.outer_short η p _ _ _ _ _

include hB hp in
theorem relax_exact :
    answers ((relax R p D hc cover e a b x y ℓ hℓ).run f) =
      (A.batchFamily η p D hc t cover).relaxed x y (R.corrections D e a b x) η := by
  rw [relax,link_run]
  exact (A.batchFamily η p D hc t cover).outer_exact x y _ η p (fun _ => Iff.rfl) _ _ _ _ _
    (saved_exact R p D hc cover e a b x y ℓ hℓ (first f) hB hp)

include hB hp in
theorem restore [Finite F] [DecidableEq L] (hd : Fintype.card X ≤ 2^t) :
    match (relax R p D hc cover e a b x y ℓ hℓ).run f with
    | none => mixedSet (D.action.comap η) C x y = ∅
    | some q => Family.Verified x y η (R.domain.restrict η R.injective) R.positions b a D t q := by
  rw [relax,link_run]
  exact (A.batchFamily η p D hc t cover).outer_restore x y _ η p (fun _ => Iff.rfl)
    R.positionsDomain R.actual R.actual_top _ _
    (saved_exact R p D hc cover e a b x y ℓ hℓ (first f) hB hp)
    (R.domain.restrict η R.injective) b a rfl A.ambient.subtype_injective R.injective hp hd R.local_order

variable (sc : Scales) (hd : ∀ B ∈ p.points, Nat.card B ≤ sc.d^10) (ht : t ≤ 100000*sc.r^2)

include hd ht in
theorem relax_children {k : ℕ} (h : ∀ B ∈ p.points, Presentation.calls sc B.card ≤ k) :
    (((relax R p D hc cover e a b x y ℓ hℓ).requests f).filterMap (recursive p D x)).length ≤
      p.points.length^2*k := by
  exact (congrArg List.length (link_left f (saved R p D hc cover e a b x y ℓ hℓ)
    (Family.outerSolver η p R.positionsDomain R.actual R.actual_top).run
    (Grid.collect (pick p D x)))).le.trans (saved_children R p D hc cover e a b x y ℓ hℓ (first f) sc hd ht h)

include hd ht in
theorem relax_count {k : ℕ} (h : ∀ B ∈ p.points, Presentation.combined sc B ℓ ≤ k) :
    ((relax R p D hc cover e a b x y ℓ hℓ).requests f).length ≤ p.points.length^2*k + 2^(20*Fintype.card X+7) :=
  link_count f _ _ (saved_count R p D hc cover e a b x y ℓ hℓ (first f) sc hd ht h)
    (fun _ => Family.outer_count η p _ _ _ _ _)

end GI.Position.Batches.Mixed.Vector
