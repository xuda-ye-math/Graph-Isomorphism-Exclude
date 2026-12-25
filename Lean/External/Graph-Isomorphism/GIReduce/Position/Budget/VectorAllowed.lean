module

public import GIReduce.Position.Budget.VectorOuter
public import GIReduce.Position.Batches.Mixed.Allowed

@[expose] public section

/-!
# The vector procedure preserves the child invariant

The commutation requirement holds along every possible continuation.
It is relevant only on the recursive component of the tagged request.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Only

theorem link_second {Q R α β : Type*} {A : Q → Type} {B : R → Type}
    (p : Query A α) (k : α → Query B β) {P : Q ⊕ R → Prop}
    (hl : ∀ q, P (.inl q)) (h : ∀ x, Only (fun q => P (.inr q)) (k x)) :
    Only P (Mixed.link p k) := by
  rw [Mixed.link]
  apply Only.bind
  · exact any_substitute _ (fun _ => ⟨hl _,fun _ => trivial⟩)
  · exact fun x => (h x).substitute (fun _ hq => ⟨hq,fun _ => trivial⟩)

end GI.Position.Batches.Mixed.Only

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

def Allowed : Question p D x → Prop
  | .inl ⟨i,_,.inr (.inl q)⟩ => (A.shrink (p.atRow i)).LocalCommutes (smaller p D x i q)
  | _ => True

theorem cell_allowed (i j : p.Index) :
    Only (fun q => Allowed p D x (.inl ⟨i,j,q⟩)) (R.vectorCell p D hc cover e a b x y i j ℓ hℓ) := by
  rw [Presentation.vectorCell]
  apply Only.assemble
  intro q
  unfold Presentation.handle Family.vectorBranch
  apply Only.link_second
  · exact fun _ => trivial
  intro c
  unfold Family.useSpan
  split
  · trivial
  unfold Family.vector
  apply Only.chain
  · unfold Context.Corrections.gatherOver
    apply Only.gather
    intro u
    exact smaller_local p D hc x i _ rfl
  · exact fun _ => trivial

theorem entry_allowed (i j : p.Index) :
    Only (fun q => Allowed p D x (.inl ⟨i,q⟩)) (entry R p D hc cover e a b x y ℓ hℓ i j) := by
  unfold entry
  exact (cell_allowed R p D hc cover e a b x y ℓ hℓ i j).substitute (fun _ hq => ⟨hq,fun _ => trivial⟩)

theorem relax_allowed :
    Only (Allowed p D x) (relax R p D hc cover e a b x y ℓ hℓ) := by
  rw [relax]
  apply Only.link
  · rw [saved]
    exact Only.grid _ _ (entry_allowed R p D hc cover e a b x y ℓ hℓ)
  · exact fun _ => trivial

def certified : Query (fun q : Subtype (Allowed p D x) => Reply p D hc cover x y q.val)
    (Tables.Subset.Result L) :=
  Only.narrow _ (relax_allowed R p D hc cover e a b x y ℓ hℓ)

end GI.Position.Batches.Mixed.Vector
