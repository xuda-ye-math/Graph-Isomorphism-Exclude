module

public import GIReduce.LogSquared.Positions.TreeDualImageCut

@[expose] public section

/-!
# One scalar power for the entire kernel, including the primary part
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function GI.FiniteAlgebra GI.LogSquared.Classical.Natural
variable {G H Q U : Type} [Group G] [Group H] [Group Q] [Group U]
    {p M : ℕ} (f : G →* H) (δ : G →* Q)
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (A : ProjectiveRight F G V)


variable (h : ImageLayer f δ p M) (hs : scalarOn δ A)

open Module

theorem power_lift (g : G) (n : ℕ) :
    ∃ c : Fˣ, ∀ x, ((A.act g).toLinearMap ^ (n+1)) x =
      (c : F) • A.act (g^(n+1)) x := by
  induction n with
  | zero =>
    exact ⟨1,fun x => by simp⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := A.act_mul (g^(n+1)) g
    refine ⟨c*d⁻¹,fun x => ?_⟩
    rw [pow_succ' _ (n+1),mul_apply_eq_comp,hc,pow_succ g (n+1),hd,map_smul,
      Units.val_mul,mul_smul,← mul_smul (↑d⁻¹ : F),Units.inv_mul,one_smul]
    rfl

include hs in
theorem common_power [Finite G] (k : G) (hk : k ∈ f.ker) :
    ∃ c : Fˣ, (A.act k).toLinearMap ^ Nat.card (f.ker.map δ) = (c : F) • (1 : End F V) := by
  have : Finite (f.ker.map δ) := Finite.of_surjective _ (δ.subgroupMap_surjective f.ker)
  let z : f.ker.map δ := ⟨δ k,mem_map_of_mem _ hk⟩
  have he : k ^ Nat.card (f.ker.map δ) ∈ δ.ker := by
    rw [MonoidHom.mem_ker,map_pow]
    exact congrArg Subtype.val (pow_card_eq_one' (x := z))
  obtain ⟨d,hd⟩ := hs _ he
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := ↥(f.ker.map δ))).ne'
  rw [hn] at hd ⊢
  obtain ⟨c,hc⟩ := power_lift A k n
  exact ⟨c*d,LinearMap.ext fun x => by rw [hc,hd,Units.val_mul,LinearMap.smul_apply,
    one_apply_eq_self,mul_smul]⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

