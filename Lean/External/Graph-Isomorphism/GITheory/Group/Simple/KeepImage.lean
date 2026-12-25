module

public import GITheory.Group.Simple.CanonicalLift

@[expose] public section

/-!
# Stabilizing one more letter in a full-image normal subgroup

If every two-point stabilizer still maps onto a nonabelian simple
quotient then a normal subgroup mapping onto it retains its image
after fixing any one point. Otherwise a point and its translate force
every lifted quotient element to centralize a nontrivial element.
-/

namespace GI.RightAction

open Simple

variable {G X T : Type*} [Group G] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (ρ : RightAction G X) (p : G →* T)

theorem keep_image {A L : Subgroup G} (x : X)
    (hn : A ≤ Subgroup.normalizer (L : Set G)) (ho : L.map p = ⊤)
    (hs : ∀ y, (A ⊓ ρ.stabilizer x ⊓ ρ.stabilizer y).map p = ⊤) :
    (L ⊓ ρ.stabilizer x).map p = ⊤ := by
  let D := L ⊓ ρ.stabilizer x
  have lift (y : X) (t : T) : ∃ b : G, (b ∈ A ∧ ρ.act x b = x) ∧
      ρ.act y b = y ∧ p b = t := by
    obtain ⟨b,⟨hb,hx⟩,he⟩ := Subgroup.mem_map.mp
      (show t ∈ (A ⊓ ρ.stabilizer x ⊓ ρ.stabilizer y).map p from
        (hs y).symm ▸ Subgroup.mem_top _)
    exact ⟨b,hb,hx,he⟩
  have hd : (D.map p).Normal := by
    constructor
    rintro _ ⟨g,hg,rfl⟩ t
    obtain ⟨b,⟨hb,hx⟩,_,rfl⟩ := lift x t
    exact ⟨b*g*b⁻¹,⟨Subgroup.le_normalizer_iff.mp hn b hb g hg.1,
      (ρ.stabilizer x).mul_mem ((ρ.stabilizer x).mul_mem hx hg.2)
        ((ρ.stabilizer x).inv_mem hx)⟩,by rw [map_mul,map_mul,map_inv]⟩
  apply hd.eq_bot_or_eq_top.resolve_left
  intro he
  have hk := (Subgroup.map_eq_bot_iff _).mp he
  obtain ⟨u,hu⟩ := exists_ne (1 : T)
  obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp (show u ∈ L.map p from ho.symm ▸ Subgroup.mem_top _)
  have hc : p a ∈ Subgroup.center T := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    obtain ⟨b,⟨hb,hx⟩,hy,rfl⟩ := lift (ρ.act x a) t
    have hfix : ρ.act x (a*b*a⁻¹*b⁻¹) = x := by
      rw [ρ.act_mul,ρ.act_mul,ρ.act_mul,hy,ρ.act_inv]
      exact (ρ.act_eq_iff _ _ _).mp hx
    have hm : a*b*a⁻¹*b⁻¹ ∈ D := by
      refine ⟨?_,hfix⟩
      rw [mul_assoc, mul_assoc, ← mul_assoc b]
      exact L.mul_mem ha (Subgroup.le_normalizer_iff.mp hn b hb _ (L.inv_mem ha))
    have h1 := MonoidHom.mem_ker.mp (hk hm)
    rw [map_mul,map_mul,map_mul,map_inv,map_inv, mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at h1
    exact h1.symm
  rw [center_bot, Subgroup.mem_bot] at hc
  exact hu hc

end GI.RightAction
