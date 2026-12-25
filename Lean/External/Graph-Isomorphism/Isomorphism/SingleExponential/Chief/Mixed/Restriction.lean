module

public import GIReduce.Position.Budget.VectorAllowed

@[expose] public section

/-!
# The exact projective action used in every recursive request

Commutation by itself does not determine this action. Inspecting
the issued questions identifies it for every possible continuation.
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

def InheritedAction : Question p D x → Prop
  | .inl ⟨i,_,.inr (.inl q)⟩ => q.D.action =
      D.restriction (Y := A.complement (p.atRow i))
        (x := (⟨x,D.source_mem _ x⟩ : D.orbitSpan (A.complement (p.atRow i)) x)) rfl
  | _ => True

theorem cell_inherited (i j : p.Index) :
    Only (fun q => InheritedAction p D x (.inl ⟨i,j,q⟩)) (R.vectorCell p D hc cover e a b x y i j ℓ hℓ) := by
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
    rfl
  · exact fun _ => trivial

theorem entry_inherited (i j : p.Index) :
    Only (fun q => InheritedAction p D x (.inl ⟨i,q⟩)) (entry R p D hc cover e a b x y ℓ hℓ i j) := by
  unfold entry
  exact (cell_inherited R p D hc cover e a b x y ℓ hℓ i j).substitute (fun _ hq => ⟨hq,fun _ => trivial⟩)

theorem relax_inherited :
    Only (InheritedAction p D x) (relax R p D hc cover e a b x y ℓ hℓ) := by
  rw [relax]
  apply Only.link
  · rw [saved]
    exact Only.grid _ _ (entry_inherited R p D hc cover e a b x y ℓ hℓ)
  · exact fun _ => trivial

theorem running_inherited (f : ∀ q, Reply p D hc cover x y q) (w : Question p D x)
    (hw : w ∈ (relax R p D hc cover e a b x y ℓ hℓ).requests f) :
    InheritedAction p D x w :=
  (relax_inherited R p D hc cover e a b x y ℓ hℓ).valid f w hw

end GI.Position.Batches.Mixed.Vector
