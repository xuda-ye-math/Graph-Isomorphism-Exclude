module

public import GITheory.Vector.Affine.Commuting
public import GITheory.Group.Services.Chief

@[expose] public section

/-!
# Detecting nontrivial linear images on a normal section

The denominator acts trivially in both parts of the affine action.
If the linear action of the numerator is nontrivial then it has no
fixed vector. If the numerator is abelian modulo the denominator,
the commuting test forces the whole cocycle to be principal.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra
open scoped IsMulCommutative

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V) (f : G → V) (A : Subgroup G)

def Silent : Prop := Kills ρ A ∧ ∀ g ∈ A, f g = 0

def fixed : Submodule F V where
  carrier := {v | ∀ a ∈ A, ρ.act a v = v}
  zero_mem' := fun _ _ => map_zero _
  add_mem' {x y} hx hy := fun g hg => by rw [map_add,hx g hg,hy g hg]
  smul_mem' c v h := fun g hg => by rw [map_smul,h g hg]

variable {ρ f A} {B : Subgroup G}

theorem fixed_stable (h : B ≤ Subgroup.normalizer (A : Set G)) :
    StableOn ρ B (fixed ρ A) := by
  intro g hg v hv a ha
  rw [← ρ.act_mul,show g*a = g*a*g⁻¹*g from (inv_mul_cancel_right _ _).symm,
    ρ.act_mul,hv _ ((Subgroup.mem_normalizer_iff.mp (h hg) a).mp ha)]

theorem noFixed [A.Normal] (hs : ρ.Simple) (ha : ¬ Kills ρ A) : NoFixed ρ A := by
  have he : fixed ρ A = ⊥ := by
    apply Or.resolve_right (hs _ ?_)
    · intro ht
      exact ha fun g hg v => (show v ∈ fixed ρ A from ht.ge Submodule.mem_top) g hg
    intro g
    rintro _ ⟨v,hv,rfl⟩
    exact fixed_stable (Subgroup.normalizer_eq_top A).ge g (Subgroup.mem_top _) v hv
  exact fun v hv => (Submodule.eq_bot_iff _).mp he v hv

theorem Silent.congr [B.Normal] (hb : Silent ρ f B) (hc : ρ.Cocycle f) {g h : G}
    (e : QuotientGroup.mk' B g = QuotientGroup.mk' B h) :
    ρ.act g = ρ.act h ∧ f g = f h := by
  have hm : h⁻¹*g ∈ B := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' B (h⁻¹*g) = 1
    rw [map_mul,map_inv,e,inv_mul_cancel])
  constructor
  · apply LinearMap.ext
    intro v
    simpa only [← ρ.act_mul,mul_inv_cancel_left] using hb.1 _ hm (ρ.act h v)
  · have he := translated ρ f hc B hb.1 h hm
    rwa [mul_inv_cancel_left,hb.2 _ hm,add_zero] at he

theorem Silent.commutes [B.Normal] (hb : Silent ρ f B) (hc : ρ.Cocycle f)
    (C : Subgroup G) (h : ∀ a ∈ A, ∀ c ∈ C,
      Commute (QuotientGroup.mk' B a) (QuotientGroup.mk' B c)) :
    CommuteOn ρ f A C := by
  intro a ha c hc'
  obtain ⟨e,t⟩ := hb.congr hc (g := a*c) (h := c*a) (by rw [map_mul,map_mul]; exact h _ ha _ hc')
  exact ⟨fun v => by rw [← ρ.act_mul,← ρ.act_mul,e],t⟩

theorem abelian_silent [Finite V] [Finite G] [B.Normal] [A.Normal]
    (hc : ρ.Cocycle f) (hs : ρ.Simple) (hn : ¬ Principal ρ f)
    (hb : Silent ρ f B) (ha : IsMulCommutative (ChiefStep.sectionGroup B A)) :
    Kills ρ A := by
  by_contra h
  have hz := noFixed hs h
  apply noncommuting hc hn hz (semisimple_normal hs A) hz
  apply hb.commutes hc
  intro a ha b hb
  exact congrArg Subtype.val (mul_comm (⟨_,Subgroup.mem_map_of_mem _ ha⟩ :
    ChiefStep.sectionGroup B A) ⟨_,Subgroup.mem_map_of_mem _ hb⟩)

end GI.Vector.Affine
