module

public import GIReduce.Algebra.Finite.TwoCopiesRows
public import GIReduce.Algebra.Finite.ModuleIso

@[expose] public section

/-!
# Finding an algebra unit carrying one subspace onto another

The input contains only the given field and algebra bases, the action,
vector coordinates, and two spanning lists. The two-copy algebra has
dimension at most four times the algebra dimension. One complementary
idempotent conjugacy test returns a matrix whose lower-left entry is
the requested unit, or certifies that no transporter exists.
-/

noncomputable section

namespace GI.FiniteAlgebra.TwoCopies

open Module

variable {F A V : Type*} [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V]
  {n : ℕ} (b : Basis (Fin n) F A) (ρ : A →ₐ[F] End F V)
  (c : Coordinates F V) (rs ts : List V)

def ambientBasis : Basis (Fin (2*(2*n))) F (Square A) :=
  (b.matrix (Fin 2) (Fin 2)).reindex
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)

variable [DecidableEq F]

def pairRows : List (Square A) :=
  let B := ambientBasis b
  basisRows B (kernelRows ((List.finRange (2*(2*n))).map B)
    ((tests ρ c rs ts).map fun (l : Square A →ₗ[F] F) => ⇑l))

theorem pairRows_correct :
    let xs := pairRows b ρ c rs ts
    xs.length ≤ 4*n ∧ LinearIndependent F xs.get ∧
      rowSpan F xs = (pairAlgebra ρ rs ts).toSubmodule := by
  let B := ambientBasis b
  let fs := (tests ρ c rs ts).map fun (l : Square A →ₗ[F] F) => ⇑l
  have h (f : Square A → F) (hf : f ∈ fs) : LinearOnSpace ⊤ f := by
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap l _
  obtain ⟨hl,he,hi⟩ := basisRows_correct B (kernelRows ((List.finRange (2*(2*n))).map B) fs)
  refine ⟨hl.trans (by omega),hi,he.trans ?_⟩
  ext M
  rw [kernelRows_correct h le_top, rowSpan_basis, and_iff_right Submodule.mem_top]
  change (∀ f ∈ fs, f M = 0) ↔ M ∈ pairAlgebra ρ rs ts
  rw [← tests_exact ρ c rs ts]
  exact List.forall_mem_map

def pairBasis : Basis (Fin (pairRows b ρ c rs ts).length) F (pairAlgebra ρ rs ts) :=
  (Basis.span (pairRows_correct b ρ c rs ts).2.1).map (LinearEquiv.ofEq _ _
    ((rowSpan_range _).symm.trans (pairRows_correct b ρ c rs ts).2.2))

theorem pairBasis_apply (i : Fin (pairRows b ρ c rs ts).length) :
    (pairBasis b ρ c rs ts i).val = (pairRows b ρ c rs ts).get i := by
  rw [pairBasis, Basis.map_apply, Basis.span_apply]
  rfl

include b c in
theorem dimension : finrank F (pairAlgebra ρ rs ts) ≤ 4*n := by
  rw [finrank_eq_card_basis (pairBasis b ρ c rs ts), Fintype.card_fin]
  exact (pairRows_correct b ρ c rs ts).1

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {k : ℕ}
  (d : Basis (Fin k) (ZMod p) F)

def answer : Intertwiner.Answer (pairAlgebra ρ rs ts)
    (coord ρ (spaces F rs ts) 0) (coord ρ (spaces F rs ts) 1) :=
  Intertwiner.compareAnswer d (pairBasis b ρ c rs ts)
    (coord_idem ρ _ _) (coord_idem ρ _ _) (complement ρ _)

def unitTest : Option A :=
  (answer b ρ c rs ts d).result.map (extract ρ (spaces F rs ts))

theorem unitTest_some {x : A} (hx : unitTest b ρ c rs ts d = some x) :
    IsUnit x ∧ (rowSpan F rs).map (ρ x) = rowSpan F ts := by
  obtain ⟨M,hM,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨hm,he⟩ := (answer b ρ c rs ts d).valid M hM
  exact extract_valid ρ (spaces F rs ts) hm he

theorem unitTest_iff : (unitTest b ρ c rs ts d).isSome ↔
    ∃ u : Aˣ, (rowSpan F rs).map (ρ u.val) = rowSpan F ts := by
  rw [unitTest, Option.isSome_map, (answer b ρ c rs ts d).found]
  exact conjugate_iff ρ (spaces F rs ts)

theorem unitTest_correct :
    match unitTest b ρ c rs ts d with
    | none => ¬∃ u : Aˣ, (rowSpan F rs).map (ρ u.val) = rowSpan F ts
    | some x => IsUnit x ∧ (rowSpan F rs).map (ρ x) = rowSpan F ts := by
  cases hx : unitTest b ρ c rs ts d with
  | none => rw [← unitTest_iff b ρ c rs ts d, hx]; simp
  | some x => exact unitTest_some b ρ c rs ts d hx

end GI.FiniteAlgebra.TwoCopies
