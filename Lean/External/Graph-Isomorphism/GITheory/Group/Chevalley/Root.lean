module

public import GITheory.Group.Classification.Root

@[expose] public section

/-!
# Root groups in overgroups, fixed subgroups, and central quotients

The two maps are kept as data so that a second commuting image can
be combined with the first before passing to the quotient.
-/

namespace GI.Chevalley

structure Root (F G : Type*) [Field F] [Group G] where
  x : F → G
  h : Fˣ → G
  add : ∀ a b, x (a+b) = x a * x b
  scale : ∀ (c : Fˣ) a, h c * x a = x ((c:F)^2 * a) * h c
  ne : ∀ a, a ≠ 0 → x a ≠ 1

namespace Root

variable {F E G T : Type*} [Field F] [Field E] [Group G] [Group T]

theorem zero (r : Root F G) : r.x 0 = 1 :=
  mul_left_cancel (a := r.x 0) (by rw [← r.add,add_zero,mul_one])

theorem sub (r : Root F G) (a b : F) : r.x (a-b) = r.x a * (r.x b)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq,← r.add,sub_add_cancel]

theorem injective (r : Root F G) : Function.Injective r.x := by
  intro a b he
  by_contra hn
  exact r.ne _ (sub_ne_zero.mpr hn) (by rw [r.sub,he,mul_inv_cancel])

theorem power (r : Root F G) : PowerScalars G F 2 :=
  ⟨r.x,r.injective,r.add,fun c => ⟨r.h c,r.scale c⟩⟩

def map (r : Root F G) (f : G →* T) (hf : Function.Injective f) : Root F T where
  x a := f (r.x a)
  h c := f (r.h c)
  add a b := by rw [r.add,map_mul]
  scale c a := by rw [← map_mul,r.scale, map_mul]
  ne a ha he := r.ne _ ha (hf (he.trans (map_one f).symm))

def restrict (r : Root E G) (ι : F →+* E) : Root F G where
  x a := r.x (ι a)
  h c := r.h (Units.map ι.toMonoidHom c)
  add a b := by rw [map_add,r.add]
  scale c a := by rw [r.scale,map_mul,map_pow]; rfl
  ne a ha := r.ne _ ((map_ne_zero ι).mpr ha)

def subgroup (r : Root F G) {K : Subgroup G} (hx : ∀ a, r.x a ∈ K)
    (hh : ∀ c, r.h c ∈ K) : Root F K where
  x a := ⟨r.x a,hx a⟩
  h c := ⟨r.h c,hh c⟩
  add a b := Subtype.ext (r.add a b)
  scale c a := Subtype.ext (r.scale c a)
  ne a ha he := r.ne a ha (congrArg Subtype.val he)

/-- A commuting second copy, possibly acted on through a different
field homomorphism. A witness against cancellation in the first
copy guarantees injectivity of the diagonal subgroup. -/
def diagonal (r s : Root F G)
    (xx : ∀ a b, Commute (r.x a) (s.x b))
    (hx : ∀ c a, Commute (r.h c) (s.x a))
    (xh : ∀ a c, Commute (r.x a) (s.h c))
    (y : G) (hy : ∀ a, a ≠ 0 → ¬ Commute (r.x a) y)
    (sy : ∀ a, Commute (s.x a) y) : Root F G where
  x a := r.x a * s.x a
  h c := r.h c * s.h c
  add a b := by rw [r.add,s.add,(xx b a).mul_mul_mul_comm]
  scale c a := by
    rw [(xh a c).symm.mul_mul_mul_comm,r.scale,s.scale,
      (hx c _).mul_mul_mul_comm]
  ne a ha he := by
    have he' : r.x a = (s.x a)⁻¹ := eq_inv_of_mul_eq_one_left he
    exact hy _ ha (he' ▸ (sy a).inv_left)

theorem sq_ne [Finite F] (hf : 4 ≤ Nat.card F) : ∃ c : Fˣ, (c:F)^2 ≠ 1 := by
  obtain ⟨c,hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  refine ⟨c,fun h => ?_⟩
  have ht := orderOf_le_of_pow_eq_one (by decide : 0 < 2)
    (show c^2 = 1 by apply Units.ext; simpa using h)
  rw [hc,Nat.card_units] at ht
  omega

theorem quotient [Finite F] (r : Root F G) (hf : 4 ≤ Nat.card F)
    (p : G →* T) (hk : p.ker ≤ Subgroup.center G) : PowerScalars T F 2 := by
  obtain ⟨c,hc⟩ := sq_ne hf
  refine ⟨fun a => p (r.x a),?_,fun a b => ?_,fun b => ⟨p (r.h b),fun a => ?_⟩⟩
  · intro a b hab
    by_contra hn
    have hm : r.x (a-b) ∈ p.ker := by
      change p (r.x (a-b)) = 1
      rw [r.sub,map_mul,map_inv,show p (r.x a) = p (r.x b) from hab,mul_inv_cancel]
    have he := Subgroup.mem_center_iff.mp (hk hm) (r.h c)
    rw [r.scale] at he
    have ht := r.injective (mul_right_cancel he)
    exact hc (mul_right_cancel₀ (sub_ne_zero.mpr hn) (ht.trans (one_mul _).symm))
  · simp only [r.add,map_mul]
  · rw [← map_mul,← map_mul,r.scale]

end Root
end GI.Chevalley
