module

public import GITheory.Vector.Affine.Fixed

@[expose] public section

/-!
# Gluing principal restrictions on commuting factors

Suppose each affine action separately has a fixed point. The
difference of the two fixed points is fixed by the second group
modulo the linear fixed space of the first. An invariant complement
splits that difference into two fixed vectors. The resulting
common affine fixed point works on the generated subgroup.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {f : G → V} {A B C : Subgroup G}

theorem CommuteOn.flip (h : CommuteOn ρ f A B) : CommuteOn ρ f B A :=
  fun b hb a ha => ⟨fun v => ((h a ha b hb).1 v).symm,(h a ha b hb).2.symm⟩

theorem CommuteOn.right (h : CommuteOn ρ f A B) (hle : C ≤ B) :
    CommuteOn ρ f A C := fun a ha c hc => h a ha c (hle hc)

theorem CommuteOn.fixes (h : CommuteOn ρ f A B) : StableOn ρ B (fixed ρ A) := by
  intro b hb v hv a ha
  rw [← (h a ha b hb).1,hv a ha]

theorem CommuteOn.equation (hc : ρ.Cocycle f) (h : CommuteOn ρ f A B)
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) :
    ρ.act a (f b) - f b = ρ.act b (f a) - f a := by
  have he := (h a ha b hb).2
  rw [hc,hc] at he
  exact sub_eq_sub_iff_add_eq_add.mpr he.symm

theorem glue [Finite V] (hc : ρ.Cocycle f) (h : CommuteOn ρ f A B)
    (hs : Semisimple ρ B) (ha : PrincipalOn ρ f A) (hb : PrincipalOn ρ f B) :
    PrincipalOn ρ f (A ⊔ B) := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨w,hw⟩ := hb
  obtain ⟨T,ht,hd,hu⟩ := hs.complement h.fixes
  obtain ⟨u,hu',t,ht',he⟩ :=
    Submodule.mem_sup.mp (hu.ge (show v-w ∈ (⊤ : Submodule F V) from Submodule.mem_top))
  have hm : ∀ b ∈ B, ρ.act b t = t := by
    intro b h₂
    have hfix : ρ.act b (v-w) - (v-w) ∈ fixed ρ A := by
      intro a h₁
      rw [map_sub (ρ.act b),sub_sub_sub_comm,hw b h₂,map_sub,map_sub,← (h a h₁ b h₂).1]
      have eq := h.equation hc h₁ h₂
      rw [← hv a h₁,map_sub] at eq
      exact sub_eq_zero.mp (by
        rw [show ρ.act b (ρ.act a v) - ρ.act a v - ρ.act a (f b) -
          (ρ.act b v - v - f b) =
          (ρ.act b (ρ.act a v) - ρ.act b v - (ρ.act a v - v)) -
          (ρ.act a (f b) - f b) by abel,eq,sub_self])
    rw [← he,map_add,add_sub_add_comm] at hfix
    have ht₁ := ((fixed ρ A).add_mem_iff_right
      ((fixed ρ A).sub_mem (h.fixes b h₂ u hu') hu')).mp hfix
    exact sub_eq_zero.mp ((Submodule.eq_bot_iff _).mp hd _ ⟨ht₁,T.sub_mem (ht b h₂ t ht') ht'⟩)
  let z := v-u
  have h₁ : ∀ a ∈ A, ρ.act a z - z = f a := by
    intro a ha
    unfold z
    rw [map_sub,hu' a ha,sub_sub_sub_cancel_right,hv a ha]
  have h₂ : ∀ b ∈ B, ρ.act b z - z = f b := by
    intro b hb
    have hz : z = w+t := by unfold z; rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add'.mp he.symm]; abel
    rw [hz,map_add,hm b hb,add_sub_add_right_eq_sub,hw b hb]
  have hle : A ⊔ B ≤ (ρ.affine f hc).stabilizer (-z) :=
    sup_le (fun a ha => (principal_iff ρ f hc z a).mp (h₁ a ha))
      (fun b hb => (principal_iff ρ f hc z b).mp (h₂ b hb))
  exact ⟨z,fun g hg => (principal_iff ρ f hc z g).mpr (hle hg)⟩

end GI.Vector.Affine
