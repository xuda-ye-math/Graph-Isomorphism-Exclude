module

public import GIReduce.LogSquared.Positions.TreeDualImageCharacter

@[expose] public section

/-!
# Projective commutation modulo a subgroup acting by scalars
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

def scalarOn := ∀ g ∈ δ.ker, ∃ c : Fˣ, ∀ x, A.act g x = (c : F) • x

variable (h : ImageLayer f δ p M) (hs : scalarOn δ A)

include hs in
theorem proportional {a b : G} (he : δ a = δ b) :
    ∃ c : Fˣ, ∀ x, A.act a x = (c : F) • A.act b x := by
  obtain ⟨d,hd⟩ := hs (a*b⁻¹) (by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel])
  obtain ⟨c,hc⟩ := A.act_mul (a*b⁻¹) b
  rw [inv_mul_cancel_right] at hc
  exact ⟨c*d,fun x => by rw [hc,hd,map_smul,Units.val_mul,mul_smul]⟩

include h hs in
theorem compatible_image : Discrepancy.Compatible A (A.comap f.ker.subtype) := by
  intro g k
  obtain ⟨c,hc⟩ := proportional δ A hs
    (show δ (k.val*g) = δ (g*k.val) by rw [map_mul,map_mul,h.central _ k.property])
  obtain ⟨a,ha⟩ := A.act_mul k.val g
  obtain ⟨b,hb⟩ := A.act_mul g k.val
  refine ⟨a⁻¹*(c*b),fun x => ?_⟩
  change A.act g (A.act k.val x) = _ • A.act k.val (A.act g x)
  rw [Units.val_mul,Units.val_mul,mul_smul,mul_smul,← hb,← hc,ha,← mul_smul,Units.inv_mul,one_smul]

def imagePair := Discrepancy.pair A (A.comap f.ker.subtype) (compatible_image f δ A h hs)

theorem imagePair_kills (g : G) :
    (δ.comp f.ker.subtype).ker ≤ ((imagePair f δ A h hs).hom g).ker := by
  intro k hk
  obtain ⟨a,ha⟩ := hs k.val hk
  apply (imagePair f δ A h hs).exact_one g k
  intro x
  change A.act g (A.act k.val x) = (↑(1 : Fˣ) : F) • A.act k.val (A.act g x)
  rw [ha,ha,map_smul,Units.val_one,one_smul]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

