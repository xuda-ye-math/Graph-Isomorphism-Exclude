module

public import GITheory.Abelian.Types.RegularCopies

@[expose] public section

/-!
# The image algebra has dimension at most the square of the simple degree

Every operator acts diagonally with the same matrix on all copies.
A single diagonal block therefore recovers the entire operator.
-/

namespace GI.Abelian.Types.Regular

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V W : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {ρ : LinearRight F G V} {τ : LinearRight F G W}

variable {n : ℕ} (e : (Fin n → V) ≃ₗ[F] W)
    (he : ∀ (g : G) x, e (fun i => ρ.act g (x i)) = τ.act g (e x))

include he in
theorem diagonal (T : τ.operators) :
    ∃ B : End F V, ∀ x, e (fun i => B (x i)) = T.val (e x) := by
  obtain ⟨T,hT⟩ := T
  change ∃ B : End F V, ∀ x, e (fun i => B (x i)) = T (e x)
  induction hT using Algebra.adjoin_induction with
  | mem T h =>
    obtain ⟨g,rfl⟩ := h
    exact ⟨_,he g⟩
  | algebraMap r => exact ⟨algebraMap F (End F V) r,fun x => map_smul e r x⟩
  | add A B _ _ ih jh =>
    obtain ⟨S,hS⟩ := ih
    obtain ⟨T,hT⟩ := jh
    refine ⟨S+T,fun x => ?_⟩
    change e ((fun i => S (x i)) + fun i => T (x i)) = _
    rw [map_add,hS,hT]
    rfl
  | mul A B _ _ ih jh =>
    obtain ⟨S,hS⟩ := ih
    obtain ⟨T,hT⟩ := jh
    refine ⟨S*T,fun x => ?_⟩
    change e (fun i => S (T (x i))) = _
    rw [hS (fun i => T (x i)),hT]
    rfl

def block (τ : LinearRight F G W) (i : Fin n) : τ.operators →ₗ[F] End F V where
  toFun T := ((LinearMap.proj i).comp e.symm.toLinearMap).comp
    (T.val.comp (e.toLinearMap.comp (LinearMap.pi (fun _ => LinearMap.id))))
  map_add' T U := LinearMap.ext fun x => congrFun
    (map_add e.symm (T.val (e (fun _ => x))) (U.val (e (fun _ => x)))) i
  map_smul' c T := LinearMap.ext fun x => congrFun
    (map_smul e.symm c (T.val (e (fun _ => x)))) i

include he in
theorem block_injective (i : Fin n) : Function.Injective (block e τ i) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro T hT
  obtain ⟨B,hB⟩ := diagonal e he T
  have h₀ (x : V) : B x = 0 := by
    have hz := LinearMap.congr_fun (LinearMap.mem_ker.mp hT) x
    change e.symm (T.val (e (fun _ => x))) i = 0 at hz
    rwa [← hB,LinearEquiv.symm_apply_apply] at hz
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  change T.val (e x) = 0
  rw [← hB,show (fun i => B (x i)) = 0 from funext fun i => h₀ _,map_zero]

include he in
theorem size [Finite V] (hn : 0 < n) :
    finrank F τ.operators ≤ finrank F V ^ 2 := by
  rw [sq,← Module.finrank_linearMap F F V V]
  exact LinearMap.finrank_le_finrank_of_injective (block_injective e he ⟨0,hn⟩)

end GI.Abelian.Types.Regular
