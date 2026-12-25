module

public import GIReduce.LogSquared.Positions.TreePassiveRoundImageSection
public import GITheory.LogSquared.Classical.Reconstruct

@[expose] public section

/-!
# Normal primary subgroups fix every vector in simple defining-characteristic representations
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service Function GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Classical.Natural
variable {G F V : Type} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* (V ≃ₗ[F] V)) (N : Subgroup G)

def primaryFixed : Submodule F V where
  carrier := {x | ∀ g ∈ N, ρ g x = x}
  zero_mem' := fun g _ => map_zero _
  add_mem' := by
    intro x y hx hy g hg
    rw [map_add,hx g hg,hy g hg]
  smul_mem' := by
    intro a x hx g hg
    rw [map_smul,hx g hg]

theorem primary_stable [N.Normal] (g : G) (x : V) (hx : x ∈ primaryFixed ρ N) :
    ρ g x ∈ primaryFixed ρ N := by
  intro h hh
  have hmem := ‹N.Normal›.conj_mem h hh g⁻¹
  rw [inv_inv] at hmem
  have he := congrArg (ρ g) (hx _ hmem)
  rw [← mul_apply_eq_comp,← map_mul,← mul_assoc,mul_inv_cancel_left,
    map_mul,mul_apply_eq_comp] at he
  exact he

variable {p : ℕ} [Fact p.Prime] [Finite F] [FiniteDimensional F V] [CharP F p]

omit [Fact p.Prime] in
include F in
theorem defining_card [Nontrivial V] : p ∣ Nat.card V := by
  let _ := Fintype.ofFinite F
  have hf : p ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff F p _).mp (Nat.cast_card_eq_zero F)
  rw [Nat.card_congr (Module.finBasis F V).equivFun.toEquiv,Nat.card_fun,Nat.card_fin]
  exact hf.trans (dvd_pow_self _ (finrank_pos (R := F) (M := V)).ne')

include p in
theorem primary_all [N.Normal] [Finite G] (hp : IsPGroup p N)
    (hi : ∀ U : Submodule F V, (∀ g : G, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∀ g ∈ N, ∀ x, ρ g x = x := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact fun _ _ _ => h.elim _ _
  | inr h =>
    let _ := Finite.of_injective _ (Module.finBasis F V).equivFun.injective
    let _ : MulAction N V := {
      smul := fun g x => ρ g.val x
      one_smul := fun x => by change ρ 1 x = x; rw [map_one]; rfl
      mul_smul := fun a b x => by change ρ (a.val*b.val) x = _; rw [map_mul]; rfl }
    have h₀ : (0 : V) ∈ MulAction.fixedPoints N V := fun g => map_zero (ρ g.val)
    obtain ⟨x,hx,he⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point
      V (defining_card (F := F) (V := V)) h₀
    have hu : x ∈ primaryFixed ρ N := fun g hg => hx ⟨g,hg⟩
    rcases hi _ (primary_stable ρ N) with hb | ht
    · rw [hb,Submodule.mem_bot] at hu
      exact (he hu.symm).elim
    intro g hg y
    have hy : y ∈ primaryFixed ρ N := ht.symm ▸ Submodule.mem_top
    exact hy g hg

end Passive

end Mixed
end GI.LogSquared.Positions
end

