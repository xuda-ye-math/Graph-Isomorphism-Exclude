module

public import GITheory.Group.Height.Outer.PSp.Recognize.Rank

@[expose] public section

/-!
# The exceptional mixed root in dimension four

The rank-two displacement with alternating form has two independent,
mutually perpendicular directions. A dual pair of vectors determines
the map on the whole space. Alternation and symmetry force
characteristic two.
-/

namespace GI.Height.OuterBudget.Symp.Recognize

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

open Module Submodule


variable {g : Sp ℓ} {u v : E × E}

structure Frame (ℓ : E →ₗ[F] F) (u v : E × E) : Prop where
  first : u ≠ 0
  second : v ∉ Submodule.span F {u}
  orth : pair ℓ u v = 0

def Special (g : Sp ℓ) : Prop :=
  ∃ u v, Frame ℓ u v ∧ g = mixed ℓ u v 1

theorem Frame.rank [Module.Finite F E] (h : Frame ℓ u v) :
    finrank F (extendsBy (Submodule.span F {u}) v) = 2 := by
  rw [extendsBy,Submodule.finrank_sup_span_singleton h.second,finrank_span_singleton h.first]

theorem expand (x y : E × E)
    (hx : pair ℓ u x = 0) (hy : pair ℓ v y = 0)
    (hxy : pair ℓ u y = 1) (hyx : pair ℓ v x = 1)
    (w : E × E) (hw : w ∈ extendsBy (Submodule.span F {u}) v) :
    w = pair ℓ w x • v + pair ℓ w y • u := by
  obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hs
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp ht
  rw [add_pair,add_pair,smul_pair,smul_pair,smul_pair,smul_pair,hx,hy,hxy,hyx,
    mul_zero,mul_zero,mul_one,mul_one,zero_add,add_zero,add_comm]

theorem self_zero (ha : ∀ x, pair ℓ x (delta g x) = 0) (x : E × E) :
    pair ℓ (delta g x) x = 0 := form_refl ℓ _ _ (ha x)

theorem special [Module.Finite F E] (hℓ : ℓ 1 = 1)
    (hr : LinearMap.range (delta g) ≤ radical g) (hg : g ≠ 1)
    (hd : finrank F (radical g) = 2) (ha : ∀ x, pair ℓ x (delta g x) = 0) :
    (2:F) = 0 ∧ Special g := by
  have hx : ∃ x, delta g x ≠ 0 := by
    by_contra! h
    exact hg (Symplectic.ext fun x => sub_eq_zero.mp (h x))
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hxy⟩ := pair_nonzero hℓ hx
  have hyx := (symmetry hr y x).trans hxy
  have hu := hr (LinearMap.mem_range_self (delta g) x)
  have hv := hr (LinearMap.mem_range_self (delta g) y)
  have hf : Frame ℓ (delta g x) (delta g y) := by
    refine ⟨hx,?_,mem_perp_left (radical_perp hu) hv⟩
    intro h
    obtain ⟨a,he⟩ := Submodule.mem_span_singleton.mp h
    rw [← he,smul_pair,self_zero ha,mul_zero] at hyx
    exact zero_ne_one hyx
  have hs : extendsBy (Submodule.span F {delta g x}) (delta g y) = radical g := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    rw [hd,hf.rank]
  constructor
  · have h := self_zero ha (x+y)
    rw [map_add,add_pair,pair_add,pair_add,self_zero ha,self_zero ha,hxy,hyx,
      zero_add,add_zero,one_add_one_eq_two] at h
    exact h
  refine ⟨_,_,hf,?_⟩
  apply Symplectic.ext
  intro z
  have hw := expand x y (self_zero ha x) (self_zero ha y) hxy hyx (delta g z)
    (hs.symm ▸ hr (LinearMap.mem_range_self (delta g) z))
  rw [symmetry hr z x,symmetry hr z y] at hw
  rw [apply_delta g z,mixed_apply hf.orth,one_mul,one_mul,hw,add_assoc]

end GI.Height.OuterBudget.Symp.Recognize
