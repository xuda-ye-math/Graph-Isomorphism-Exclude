module

public import GIReduce.Bound.LogSquared.Factors.Direct
public import GIReduce.Table.Fixed.Estimates.Outer

@[expose] public section

/-!
# One abelian mass bound and the individual widths for all primitive affine chains
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

namespace FirstLayer
open GI.Service GI.ChiefStep
variable (hp : ρ.Primitive)

def massPower := 14+2*(2+CFSG.Scale.outerPower)

variable (hn : n ≤ N) (main : GI.CFSG)

include hn main hp in
theorem mass (C : Chain ρ.toPerm.range n ⊥) :
    ((cover D ρ).liftChain C).sizes.prod ≤ N^massPower := by
  rw [Projection.lift_sizes,← C.ascending_prod,C.ascending.abelianOrder_eq]
  have hu := hp.range.abelian_product (points ρ).faithful main.outer_order.degree
  rw [Nat.card_fin] at hu
  exact hu.trans (Nat.pow_le_pow_left hn _)

variable (ha : IsMulCommutative (piece D ρ hp).sub)

include ha hn in
theorem active_bound {B U : Subgroup ρ.toPerm.range} [B.Normal] [U.Normal]
    (a : Factor n B U) (h : ¬ IsMulCommutative (sectionGroup B U)) :
    Factor.ShortPower B U N := by
  have := section_normal (B := B) (U := U)
  obtain ⟨T,_,_,_,_,ι,_,_,⟨e⟩⟩ := a.chief.section_minimal.power h
  have ht : Nat.card (ι → T) ∣ Nat.card ρ.toPerm.range := by
    rw [← Nat.card_congr e.toEquiv]
    exact (U.card_map_dvd _).trans U.card_subgroup_dvd_card
  have hm := hp.range.affine_multiplicity (points ρ).faithful (piece D ρ hp).ne ht
  rw [Nat.card_fin] at hm
  exact Factor.ShortPower.of_equiv e
    (hm.trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 hn)))

include ha hn in
theorem affine_narrow (C : Chain ρ.toPerm.range n ⊥) :
    ((cover D ρ).liftChain C).narrow N := by
  apply Projection.lift_narrow
  suffices ∀ {B}, ∀ Q : Chain ρ.toPerm.range n B, Q.narrow N from this C
  intro B Q
  induction Q with
  | top => exact True.intro
  | step a _ ih => exact ⟨active_bound D ρ hp hn ha a,ih⟩

end FirstLayer

end GI.LogSquared.Wide.Factors
end
