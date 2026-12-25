module

public import GITheory.Vector.Affine.Translations

@[expose] public section

/-!
# Restricting a cocycle to a normal subgroup

A principal restriction is specified by one vector. Two choices
differ by a fixed vector. On a normal subgroup with no fixed
vectors, the unique affine fixed point is global.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V) (f : G → V)

def PrincipalOn (J : Subgroup G) : Prop := ∃ v : V, ∀ g ∈ J, ρ.act g v - v = f g

def Principal : Prop := ∃ v : V, ∀ g, ρ.act g v - v = f g

def NoFixed (J : Subgroup G) : Prop := ∀ v, (∀ g ∈ J, ρ.act g v = v) → v = 0

variable (hc : ρ.Cocycle f)

theorem principal_iff (v : V) (g : G) :
    ρ.act g v - v = f g ↔ (ρ.affine f hc).act (-v) g = -v := by
  change _ ↔ ρ.act g (-v) + f g = -v
  rw [map_neg,neg_add_eq_iff_eq_add,← sub_eq_add_neg]
  exact eq_comm

theorem unique (J : Subgroup G) (hn : NoFixed ρ J) (v w : V)
    (hv : ∀ a ∈ J, (ρ.affine f hc).act v a = v)
    (hw : ∀ a ∈ J, (ρ.affine f hc).act w a = w) : v = w := by
  apply sub_eq_zero.mp
  apply hn
  intro g hg
  rw [map_sub,← add_sub_add_right_eq_sub _ _ (f g)]
  exact congrArg₂ (· - ·) (hv g hg) (hw g hg)

include hc in
theorem normal (J : Subgroup G) [J.Normal] (hn : NoFixed ρ J)
    (h : PrincipalOn ρ f J) : Principal ρ f := by
  obtain ⟨v,hv⟩ := h
  have hfix : ∀ g ∈ J, (ρ.affine f hc).act (-v) g = -v :=
    fun g hg => (principal_iff ρ f hc v g).mp (hv g hg)
  refine ⟨v,fun g => (principal_iff ρ f hc v g).mpr
    (unique ρ f hc J hn _ _ ?_ hfix)⟩
  intro a ha
  rw [← RightAction.act_mul,show g*a = (g*a*g⁻¹)*g from (inv_mul_cancel_right _ _).symm,
    RightAction.act_mul,hfix _ (Subgroup.Normal.conj_mem a ha g)]

end GI.Vector.Affine
