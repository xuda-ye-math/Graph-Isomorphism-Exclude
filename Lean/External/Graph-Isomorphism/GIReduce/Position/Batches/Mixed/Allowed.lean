module

public import GIReduce.Position.Batches.Mixed.Rules
public import GIReduce.Position.Batches.Mixed.Compress

@[expose] public section

/-!
# Only smaller mixed transport questions occur

The property is proved for every continuation of the adaptive query.
Each vector request uses the same restricted projective action, so its
coefficient algebra and the choice of coset do not affect the proof.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Tables GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module BudgetTest Coupling WreathAction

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
  (x y : V)

def smaller (i : p.Index) (q : VectorQuestion p D x i) :
    Context F (A.shrink (p.atRow i)).ambient (D.orbitSpan (A.complement (p.atRow i)) x) q.B :=
  q.D.pullback (A.retainedEquiv (p.atRow i)).symm.toMonoidHom

def Allowed : Question p D x → Prop
  | .inl ⟨i,.inl q⟩ => (A.shrink (p.atRow i)).LocalCommutes (smaller p D x i q)
  | .inl ⟨_,.inr _⟩ => True
  | .inr _ => True

include hc in
omit [DecidableEq G] [DecidableEq F] in
theorem smaller_local (i : p.Index) (q : VectorQuestion p D x i)
    (he : q.D.action = D.restriction (Y := A.complement (p.atRow i))
      (x := (⟨x,D.source_mem _ x⟩ : D.orbitSpan (A.complement (p.atRow i)) x)) rfl) :
    (A.shrink (p.atRow i)).LocalCommutes (smaller p D x i q) :=
  A.inherit_local (p.atRow i) D
    (x := (⟨x,D.source_mem _ x⟩ : D.orbitSpan (A.complement (p.atRow i)) x)) rfl q.D hc he

namespace Presentation

theorem entry_allowed (i j : p.Index) :
    Only (fun q => Allowed p D x (.inl ⟨i,q⟩)) (R.entry p D hc cover e a b x y i j) := by
  unfold entry Layout.cellProgram
  apply Only.assemble
  intro q
  unfold Family.ordinaryScan
  split
  · trivial
  unfold Family.ordinary
  apply Only.chain
  · unfold Context.Corrections.gatherOver
    apply Only.gather
    intro j
    exact smaller_local p D hc x i _ rfl
  · exact fun _ => trivial

theorem relax_allowed :
    Only (Allowed p D x) (R.relax p D hc cover e a b x y) := by
  rw [relax]
  apply Only.link
  · rw [table]
    exact Only.grid _ _ (R.entry_allowed p D hc cover e a b x y)
  · exact fun _ => trivial

def certified : Query (fun q : Subtype (Allowed p D x) => Reply p D hc cover x q.val)
    (Option (GeneratorCoset L)) :=
  Only.narrow _ (R.relax_allowed p D hc cover e a b x y)

end Presentation
end GI.Position.Batches.Mixed
