module

public import GITheory.Vector.Affine.Local

@[expose] public section

/-!
# Reflecting principal restrictions from a component quotient

The difference between a lifted principal map and the cocycle
takes values in the factor's fixed space. It is additive on that
factor and vanishes on its commutators. Perfectness modulo the
silent denominator therefore makes the difference zero.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra Subgroup
open scoped commutatorElement

variable {F G V I : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {f : G → V} {A B M : Subgroup G}

theorem residual_zero (hc : ρ.Cocycle f) (hb : Silent ρ f B) (hp : A ≤ ⁅A,A⁆ ⊔ B)
    (hf : ∀ a ∈ A, f a ∈ fixed ρ A) : ∀ a ∈ A, f a = 0 := by
  have hd : ⁅A,A⁆ ≤ ρ.cocycleKernel f hc := by
    apply commutator_le.mpr
    intro a ha b h₁
    change f ⁅a,b⁆ = 0
    rw [show ⁅a,b⁆ = a*b*(b*a)⁻¹ from by
      rw [commutatorElement_def,mul_inv_rev,mul_assoc],ρ.cocycle_fiber f hc,hc,hc,
      hf a ha b h₁,hf b h₁ a ha,add_comm]
  have h : A ≤ ρ.cocycleKernel f hc := hp.trans (sup_le hd (fun x hx => hb.2 x hx))
  exact fun _ hx => h hx

theorem lift_principal (hc : ρ.Cocycle f) (hb : Silent ρ f B) (hp : A ≤ ⁅A,A⁆ ⊔ B)
    (v : V) (he : ∀ a ∈ A, (ρ.act a v - v) - f a ∈ fixed ρ A) :
    PrincipalOn ρ f A := by
  let t : G → V := fun g => ρ.act g v - v - f g
  have ht : ρ.Cocycle t := by
    intro g h
    dsimp only [t]
    rw [ρ.act_mul,hc,map_sub,map_sub]
    abel
  have hs : Silent ρ t B :=
    ⟨hb.1,fun g hg => by dsimp only [t]; rw [hb.1 g hg,hb.2 g hg,sub_self,sub_zero]⟩
  exact ⟨v,fun a ha => sub_eq_zero.mp (residual_zero ht hs hp he a ha)⟩

namespace System

variable (S : System ρ f M I) (i : I) [Finite V] [Finite I] [Finite G] [M.Normal]
    (hs : ρ.Simple) (hc : ρ.Cocycle f) (hm : NoFixed ρ M) (hn : ¬ Principal ρ f)
    (hb : Silent ρ f B) (hp : S.A i ≤ ⁅S.A i,S.A i⁆ ⊔ B)

include hs hc hm hn hb hp

theorem local_nonprincipal :
    ¬ PrincipalOn (S.localLinear i) (S.localOffset i) (S.part i) := by
  rintro ⟨u,hu⟩
  obtain ⟨v,rfl⟩ := (S.window i).mkQ_surjective u
  apply S.restriction hc hs hm hn i
  refine lift_principal hc hb hp v ?_
  intro a ha
  let g : S.localGroup i := ⟨a,S.in_local hs hc hm hn i (S.inside i ha)⟩
  have he := hu g ha
  rw [S.local_apply,← map_sub] at he
  exact (Submodule.Quotient.eq _).mp he

end System
end GI.Vector.Affine
