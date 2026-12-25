module

public import GITheory.Group.Semisimple.Components
public import GITheory.Group.Linear.PrimePart.Width
public import Mathlib.GroupTheory.NoncommPiCoprod

@[expose] public section

/-!
# Logarithmic width of a mixed socle

Pairwise commuting embeddings of centerless simple factors combine
to an injection on the whole direct product. A prime-complement
bound then controls the sum of the multiplicities, independent of
the simple isomorphism types.
-/

namespace GI

open Subgroup

theorem Simple.product_injective {Q ι : Type*} [Group Q] [Fintype ι]
    {T : ι → Type*} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    [∀ i, Group.IsPerfect (T i)] (f : ∀ i, T i →* Q)
    (hf : ∀ i, Function.Injective (f i))
    (hc : Pairwise fun i j => ∀ x y, Commute (f i x) (f j y)) :
    Function.Injective (MonoidHom.noncommPiCoprod f hc) := by
  classical
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  rw [mem_bot]
  funext i
  suffices x i ∈ center (T i) by
    rw [Simple.center_bot] at this
    exact mem_bot.mp this
  rw [MonoidHom.mem_ker] at hx
  apply mem_center_iff.mpr
  intro y
  have he : x * Pi.mulSingle i y * x⁻¹ =
      (Pi.mulSingle i (x i * y * (x i)⁻¹) : ∀ j, T j) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    simp [Pi.mulSingle_eq_of_ne h]
  have hh := congrArg (MonoidHom.noncommPiCoprod f hc) he
  rw [map_mul,map_mul,map_inv,hx,one_mul,inv_one,mul_one,
    MonoidHom.noncommPiCoprod_mulSingle,MonoidHom.noncommPiCoprod_mulSingle] at hh
  exact (eq_mul_inv_iff_mul_eq.mp (hf i hh))

namespace RadicalFree

variable {Q : Type*} [Group Q] [Finite Q] [Fintype (minima Q)]
    (P : ∀ M : minima Q, Power M)

theorem width {p n : ℕ} (h : Linear.PrimePart.Capped Q p n) (hp : p.Prime) :
    Nat.card (Index P) ≤ 13 * Nat.clog 2 n := by
  have hc : Pairwise fun i j => ∀ x y, Commute (component P i x) (component P j y) :=
    fun i j hij => components_commute P i j hij
  exact h.width hp _ (Simple.product_injective (component P) (component_injective P) hc)

end RadicalFree

end GI
