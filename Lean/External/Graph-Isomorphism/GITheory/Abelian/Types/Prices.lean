module

public import GITheory.Abelian.Types.Kernels
public import GITheory.Abelian.Preliminary.Ledger

@[expose] public section

/-!
# Preliminary prices of principal kernel images

An irreducible model prices the entire isotypic component once,
independently of its multiplicity. The sum of these prices fits
in the original module's bit budget.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} [Finite V]

theorem image_representation (hs : Semisimple ρ H) (a : Index ρ H) :
    ∃ σ : image a →* (simple a ≃ₗ[F] simple a),
      Function.Injective σ ∧ GI.Linear.Irreducible σ := by
  obtain ⟨e⟩ := image_equiv hs a
  refine ⟨(model a).left.range.subtype.comp e.toMonoidHom,
    Subtype.val_injective.comp e.injective,(irreducible a).nontrivial,?_⟩
  intro U hu
  apply (irreducible a).invariant U
  intro g
  obtain ⟨k,rfl⟩ := e.surjective g
  exact hu k

theorem simple_size [Finite F] {w : ℕ} (hw : Nat.card F ≤ 2^w) (a : Index ρ H) :
    Nat.card (simple a) ≤ 2^(degree a*w) := by
  rw [Module.natCard_eq_pow_finrank (K := F),mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hw _

theorem image_admissible [Finite F] (hs : Semisimple ρ H) {w : ℕ}
    (hw : Nat.card F ≤ 2^w) (a : Index ρ H) :
    Preliminary.Admissible (image a) (degree a*w) := by
  obtain ⟨_,hf,hi⟩ := image_representation hs a
  exact Preliminary.admissible hf hi (simple_size hw a)

variable [H.Normal]

theorem total_price [Fintype (Index ρ H)] (hs : ρ.Simple) (w : ℕ) :
    Preliminary.total (fun a : Index ρ H => degree a*w) ≤ finrank F V*w := by
  by_cases he : Nonempty (Index ρ H)
  · obtain ⟨a⟩ := he
    unfold Preliminary.total
    simp_rw [fun i => degree_eq hs i a]
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← mul_assoc,← Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_right _ (mass hs a)
  · have := not_nonempty_iff.mp he
    simp [Preliminary.total]

omit [H.Normal] in
scoped instance finite_image (a : Index ρ H) : Finite (image a) :=
  Finite.of_injective (fun u : image a => fun x : part a => u.val x)
    (fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h)))

theorem image_uniform (hs : ρ.Simple) :
    (∀ a : Index ρ H, ¬ Preliminary.success (image a)) ∨
      ∃ E : ∀ a : Index ρ H, Subgroup (image a), ∃ _ : ∀ a, (E a).Characteristic,
      ∀ a, Heavy.Accept (E a) :=
  Preliminary.uniform (K := fun a : Index ρ H => image a) (image_iso hs)

end GI.Abelian.Types
