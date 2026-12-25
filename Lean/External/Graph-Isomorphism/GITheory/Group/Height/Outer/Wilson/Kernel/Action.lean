module

public import GITheory.Group.Height.Outer.Wilson.Kernel.Basic
public import Mathlib.RingTheory.IntegralDomain

@[expose] public section

/-!
# Detecting successive derived subgroups

An action whose maps commute after observing a parameter has a
commutator subgroup that preserves that parameter. Applied to a
root character, each map is an integer power on the cyclic image.
The first derived subgroup therefore preserves all the characters.
-/

namespace GI.Wilson.RootData

variable {G B : Type*} [Group G] [Group B] (ρ : B →* MulAut G)

def via (H : Subgroup G) (ht : ∀ b, H.map (ρ b).toMonoidHom = H) : B →* MulAut H :=
  MonoidHom.mk' (fun b => ((ρ b).subgroupMap H).trans (MulEquiv.subgroupCongr (ht b)))
    (fun a b => MulEquiv.ext fun x =>
      Subtype.ext (show ρ (a*b) x.val = (ρ a * ρ b) x.val by rw [map_mul]))

theorem via_apply (H : Subgroup G) (ht : ∀ b, H.map (ρ b).toMonoidHom = H) (b : B) (h : H) :
    (via ρ H ht b h).val = ρ b h.val := rfl

theorem observe {J : Type*} (f : G → J) {d : ℕ}
    (comm : ∀ a ∈ Subgroup.derivedSeries B d, ∀ b ∈ Subgroup.derivedSeries B d,
      ∀ x, f (ρ a (ρ b x)) = f (ρ b (ρ a x)))
    (c : B) (hc : c ∈ Subgroup.derivedSeries B (d+1)) (x : G) : f (ρ c x) = f x := by
  let K : Subgroup B :=
    { carrier := {a | ∀ y, f (ρ a y) = f y}
      one_mem' := fun y => by rw [map_one,MulAut.one_apply]
      mul_mem' := by
        intro a b ha hb y
        rw [map_mul,MulAut.mul_apply,ha,hb]
      inv_mem' := by
        intro a ha y
        have he := ha (ρ a⁻¹ y)
        rw [map_inv,MulAut.inv_apply,MulEquiv.apply_symm_apply] at he
        rw [map_inv,MulAut.inv_apply]
        exact he.symm }
  have h : Subgroup.derivedSeries B (d+1) ≤ K := by
    rw [Subgroup.derivedSeries_succ]
    refine Subgroup.commutator_le.mpr fun a ha b hb y => ?_
    rw [commutatorElement_def,map_mul,map_mul,map_mul,MulAut.mul_apply,
      MulAut.mul_apply,MulAut.mul_apply,comm a ha b hb,map_inv,map_inv,
      MulAut.inv_apply,MulAut.inv_apply,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  exact h hc x

private theorem cyclic_power {C : Type*} [Group C] [IsCyclic C]
    (χ : G →* C) (onto : Function.Surjective χ) (a : MulAut G)
    (stable : ∀ h, χ h = 1 → χ (a h) = 1) :
    ∃ n : ℤ, ∀ h, χ (a h) = χ h ^ n := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨g,rfl⟩ := onto u
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hu (χ (a g)))
  refine ⟨n,fun h => ?_⟩
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (hu (χ h))
  have he := stable (h * (g ^ m)⁻¹) (by rw [map_mul,map_inv,map_zpow,hm,mul_inv_cancel])
  rw [map_mul,map_inv,map_mul,map_inv,map_zpow,map_zpow,mul_inv_eq_one] at he
  rw [he,← hn,← hm,← zpow_mul,← zpow_mul,mul_comm]

variable {I F : Type*} [Field F] {H : Subgroup G} {X : I → Subgroup G}
    {τ : F ≃+* F} (w : RootData H X τ)
    (hx : ∀ b i, (X i).map (ρ b).toMonoidHom = X i)
    (ht : ∀ b, H.map (ρ b).toMonoidHom = H)

include hx ht in
theorem character_stable (i : I) (b : B) (h : H) (hh : w.χ i h = 1) :
    w.χ i (via ρ H ht b h) = 1 := by
  apply (w.fixes_one_iff i _).mp
  obtain ⟨x,hx',he⟩ := (hx b i).ge (w.x_mem i 1 0)
  change ρ b x = w.x i 1 0 at he
  rw [via_apply,← he,← map_inv,← map_mul,← map_mul,w.fixes i h hh hx']

include hx ht in
theorem derived_character [Finite F] (i : I) (c : B) (hc : c ∈ Subgroup.derivedSeries B 1) (h : H) :
    w.χ i (via ρ H ht c h) = w.χ i h := by
  refine observe (via ρ H ht) (w.χ i) (d := 0) ?_ c hc h
  intro a _ b _ y
  obtain ⟨m,hm⟩ := cyclic_power (w.χ i) (w.onto i) (via ρ H ht a)
    (w.character_stable ρ hx ht i a)
  obtain ⟨n,hn⟩ := cyclic_power (w.χ i) (w.onto i) (via ρ H ht b)
    (w.character_stable ρ hx ht i b)
  rw [hm,hn,hn,hm,← zpow_mul,← zpow_mul,mul_comm]

end GI.Wilson.RootData
