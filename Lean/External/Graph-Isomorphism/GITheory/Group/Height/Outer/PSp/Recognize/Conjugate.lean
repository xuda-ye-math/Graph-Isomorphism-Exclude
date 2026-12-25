module

public import GITheory.Group.Height.Outer.PSp.Recognize.Exceptional

@[expose] public section

/-!
# Single conjugacy class of the exceptional elements

The two directions of a mixed root form an ordered independent
isotropic pair. First move the initial vector and then use its
stabilizer to move the second one.
-/

namespace GI.Height.OuterBudget.Symp.Recognize

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

open Module Submodule


variable {g a : Sp ℓ} {u v x y : E × E}

theorem move_nonzero (ℓ : E →ₗ[F] F) (hu : u ≠ 0) (hx : x ≠ 0) :
    ∃ k : Sp ℓ, k.val u = x := by
  obtain ⟨k,hk⟩ := Symplectic.transitive ℓ u hu
  obtain ⟨l,hl⟩ := Symplectic.transitive ℓ x hx
  refine ⟨includeSL ℓ l * (includeSL ℓ k)⁻¹,?_⟩
  rw [← hk,← Symplectic.mul_apply,inv_mul_cancel_right]
  exact hl

theorem Frame.move (k : Sp ℓ) (h : Frame ℓ u v) : Frame ℓ (k.val u) (k.val v) := by
  refine ⟨(map_ne_zero_iff _ k.val.injective).mpr h.first,?_,by rw [preserve,h.orth]⟩
  intro hs
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hs
  exact h.second (Submodule.mem_span_singleton.mpr ⟨c,k.val.injective (by rw [map_smul,hc])⟩)

theorem Frame.perpendicular (h : Frame ℓ u v) :
    v ∈ perp ℓ (Submodule.span F {u}) := by
  apply mem_perp.mpr
  intro w hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [smul_pair,h.orth,mul_zero]

theorem mixed_conjugate (k : Sp ℓ) (u v : E × E) (c : F) :
    k * mixed ℓ u v c * k⁻¹ = mixed ℓ (k.val u) (k.val v) c := by
  have h (x : E × E) (d : F) : MulAut.conj k (scaled ℓ x d) = scaled ℓ (k.val x) d :=
    scaled_conjugate _ _ _
  rw [← MulAut.conj_apply,mixed,mixed,map_mul,map_mul,h,h,h,map_add]

variable [Module.Finite F E]

theorem move_pair (hℓ : ℓ 1 = 1) (h : Frame ℓ u v) (h' : Frame ℓ x y) :
    ∃ k : Sp ℓ, k.val u = x ∧ k.val v = y := by
  obtain ⟨k,hk⟩ := move_nonzero ℓ h.first h'.first
  have he := h.move k
  rw [hk] at he
  obtain ⟨l,hl,hl'⟩ := send hℓ he.perpendicular he.second h'.perpendicular h'.second
  exact ⟨l*k,by rw [Symplectic.mul_apply,hk,hl x (Submodule.subset_span (Set.mem_singleton _))],
    by rw [Symplectic.mul_apply,hl']⟩

theorem Special.conjugate (hℓ : ℓ 1 = 1) (hg : Special g) (ha : Special a) :
    IsConj g a := by
  obtain ⟨u,v,h,rfl⟩ := hg
  obtain ⟨x,y,h',rfl⟩ := ha
  obtain ⟨k,hk,hk'⟩ := move_pair hℓ h h'
  exact isConj_iff.mpr ⟨k,by rw [mixed_conjugate,hk,hk']⟩

theorem small_class [Finite F] [Finite E] [Finite (Sp ℓ)] (hℓ : ℓ 1 = 1)
    (hg : g ≠ 1) (hp : g ^ ringChar F = 1)
    (hc : count g ⊥ < Nat.card F ^ (2 * finrank F E)) :
    (∃ v c, g = scaled ℓ v c) ∨
      (2:F) = 0 ∧ finrank F E = 2 ∧ Special g := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have hn := nilpotent hp
  obtain ⟨hs,hd⟩ := small_count hℓ (rank_pos hg hn) hc
  have hr := range_le hℓ (fixed_perp hℓ hn hs)
  rcases hd with h|⟨h,he⟩
  · exact Or.inl (rank_one hℓ hr h)
  obtain ⟨h2,hg'⟩ := special hℓ hr hg h (alternating hs (by omega))
  exact Or.inr ⟨h2,he,hg'⟩

end GI.Height.OuterBudget.Symp.Recognize
