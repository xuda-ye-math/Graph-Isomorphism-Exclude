module

public import GITheory.Group.Simple.Points

@[expose] public section

/-!
# Short tests from regular or semiregular normal subgroups

Fixing a point and one of its translates forces commutation with
the translating element of a semiregular normal subgroup. For a
regular subgroup, the translates by a short generating list give a
base. For a subgroup with nontrivial simple image, one translate is
enough to force that image into a proper centralizer.
-/

namespace GI.RightAction

variable {G X T : Type*} [Group G] [Group T] {ρ : RightAction G X}
  {M : Subgroup G} {x : X}

def FreeAt (ρ : RightAction G X) (M : Subgroup G) (x : X) : Prop :=
  ∀ g ∈ M, ρ.act x g = x → g = 1

theorem FreeAt.unique (h : ρ.FreeAt M x) {a b : G} (ha : a ∈ M) (hb : b ∈ M)
    (he : ρ.act x a = ρ.act x b) : a = b := by
  apply mul_inv_eq_one.mp
  apply h _ (M.mul_mem ha (M.inv_mem hb))
  rw [ρ.act_mul, he, ρ.act_inv]

theorem FreeAt.commutes [hm : M.Normal] (h : ρ.FreeAt M x) (a : G) (ha : a ∈ M)
    (g : G) (hg : ρ.act x g = x) (hga : ρ.act (ρ.act x a) g = ρ.act x a) :
    a * g = g * a := by
  have he : a = g * a * g⁻¹ := by
    apply h.unique ha (hm.conj_mem a ha g)
    rw [ρ.act_mul, ρ.act_mul, hg]
    exact ((ρ.act_eq_iff _ _ _).mp hga).symm
  exact (mul_inv_eq_iff_eq_mul.mp he.symm).symm

theorem free_centralizer (hf : Function.Injective ρ.toPerm)
    (ht : (ρ.comap M.subtype).Transitive) (x : X) :
    ρ.FreeAt (Subgroup.centralizer (M : Set G)) x := by
  intro g hg hx
  apply ρ.eq_of_act_eq hf
  intro y
  obtain ⟨a, rfl⟩ := ht x y
  rw [comap_act, Subgroup.subtype_apply, ← ρ.act_mul, Subgroup.mem_centralizer_iff.mp hg a.val a.property,
    ρ.act_mul, hx, ρ.act_one]

theorem free_commutative [hc : IsMulCommutative M] (hf : Function.Injective ρ.toPerm)
    (ht : (ρ.comap M.subtype).Transitive) (x : X) : ρ.FreeAt M x := by
  intro g hg
  apply free_centralizer hf ht x
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  exact congrArg Subtype.val ((isMulCommutative_iff.mp hc) (⟨y, hy⟩ : M) ⟨g, hg⟩)

variable [hm : M.Normal]

theorem free_of_surjective_stabilizer (hf : Function.Injective ρ.toPerm)
    (ht : (ρ.comap M.subtype).Transitive) (p : G →* T)
    (hi : Function.Injective (p.comp M.subtype))
    (hs : ∀ t, ∃ g ∈ ρ.stabilizer x, p g = t) : ρ.FreeAt M x := by
  intro a ha hax
  apply ρ.eq_of_act_eq hf
  intro y
  obtain ⟨b, rfl⟩ := ht x y
  obtain ⟨g, hg, hp⟩ := hs (p b.val)
  have he : b.val * a * b.val⁻¹ = g * a * g⁻¹ := by
    apply congrArg Subtype.val (hi (a₁ := ⟨_, hm.conj_mem a ha b.val⟩)
      (a₂ := ⟨_, hm.conj_mem a ha g⟩) ?_)
    change p (b.val * a * b.val⁻¹) = p (g * a * g⁻¹)
    simp [hp]
  have hy : ρ.act x (b.val * a * b.val⁻¹) = x := by
    rw [he, ρ.act_mul, ρ.act_mul, (ρ.mem_stabilizer _ _).mp hg, hax]
    exact (ρ.act_eq_iff x x g).mp hg
  rw [ρ.act_mul, ρ.act_mul] at hy
  rw [comap_act, ρ.act_one]
  simpa using congrArg (fun z => ρ.act z b.val) hy

namespace ShortTest

theorem regular [Finite X] [Nontrivial T] (p : G →* T)
    (hf : Function.Injective ρ.toPerm) (ht : (ρ.comap M.subtype).Transitive)
    (h : ρ.FreeAt M x) : ρ.ShortTest p := by
  have hi : Function.Injective (fun a : M => ρ.act x a.val) :=
    fun a b he => Subtype.ext (h.unique a.property b.property he)
  have : Finite M := Finite.of_injective _ hi
  obtain ⟨s, hs, hl⟩ := exists_short_generators M
  have hlen := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (hl.trans (Nat.card_le_card_of_injective _ hi))
  obtain ⟨t, ht'⟩ := exists_ne (1 : T)
  refine of_list (x :: s.map (fun a => ρ.act x a.val)) (by simp) (by simp; omega) t ?_
  intro g hg
  have hgx := hg x List.mem_cons_self
  have hmap : listGroup (s.map M.subtype) = M := by
    rw [listGroup_map, hs, Subgroup.map_top, Subgroup.subtype_range]
  have hc : g ∈ Subgroup.centralizer (M : Set G) := by
    rw [← hmap]
    unfold listGroup
    rw [Subgroup.centralizer_closure]
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact h.commutes a.val a.property g hgx
      (hg _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ha)))
  rw [free_centralizer hf ht x g hc hgx, map_one]
  exact Ne.symm ht'

theorem injective_restriction [Finite X] [Nontrivial T] (p : G →* T)
    (hf : Function.Injective ρ.toPerm) (ht : (ρ.comap M.subtype).Transitive)
    (hi : Function.Injective (p.comp M.subtype)) (x : X) : ρ.ShortTest p := by
  by_cases hs : ∀ t, ∃ g ∈ ρ.stabilizer x, p g = t
  · exact regular p hf ht (free_of_surjective_stabilizer hf ht p hi hs)
  · push Not at hs
    obtain ⟨t, ht'⟩ := hs
    exact singleton x t ht'

theorem semiregular [Finite X] [Nontrivial X] [IsSimpleGroup T] [Group.IsPerfect T]
    (p : G →* T) (h : ρ.FreeAt M x) (hk : ¬ M ≤ p.ker) : ρ.ShortTest p := by
  obtain ⟨a, ha, hpa⟩ := Set.not_subset.mp hk
  have hc : p a ∉ Subgroup.center T := by
    rw [Simple.center_bot, Subgroup.mem_bot]
    exact hpa
  rw [Subgroup.mem_center_iff] at hc
  push Not at hc
  obtain ⟨t, ht⟩ := hc
  apply pair x (ρ.act x a) t
  intro g hg hy he
  have hcomm := congrArg p (h.commutes a ha g hg hy)
  rw [map_mul, map_mul, he] at hcomm
  exact ht hcomm.symm

end ShortTest

end GI.RightAction
