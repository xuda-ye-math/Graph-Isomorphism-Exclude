module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Dual
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Rows

@[expose] public section

/-!
# Restricting the projection test to a represented matrix algebra

An injective realization of the matrix algebra preserves the two
systems of product equations. Replacing a lift by a scalar multiple
also leaves the first system unchanged. The second system recovers
a section followed by the quotient, without a visible quotient basis.
-/

noncomputable section

namespace GI.FiniteAlgebra.Partial

open Module GI.Vector.Coordinates.Alternating

variable {F K V A : Type} [Field F] [Field K] [AddCommGroup V] [Module K V]
    [Ring A] [Algebra F A]
    (r : End K V → A) (hi : Function.Injective r) (hm : ∀ x y, r (x*y) = r x * r y)

def Represents (D : Submodule K V) (J : List A) (F : Type) [Field F] [Algebra F A] : Prop :=
  ∀ X, X ∈ rowSpan F J ↔ ∃ E, r E = X ∧ ∀ v ∈ D, E v = 0

section

variable {H : Type} [Group H] (ρ : ProjectiveRight K H V) (S : Subgroup H) (L : List A)

def Covers : Prop :=
  (∀ X ∈ L, ∃ g ∈ S, ∃ a : Kˣ, r ((a : K) • (ρ.act g).toLinearMap) = X) ∧
    (∀ g ∈ S, ∃ X ∈ L, ∃ a : Kˣ, r ((a : K) • (ρ.act g).toLinearMap) = X)

include hi hm in
theorem read_products (E X Y : End K V) (a b : Kˣ) :
    r E * r ((a : K) • X) * r ((b : K) • Y) =
      r E * r ((b : K) • Y) * r ((a : K) • X) ↔ E * X * Y = E * Y * X := by
  rw [← hm,← hm,← hm,← hm,hi.eq_iff,mul_smul_comm,mul_smul_comm,mul_smul_comm,
    mul_smul_comm,smul_mul_assoc,smul_mul_assoc,smul_comm (b : K),
    (smul_right_injective _ a.ne_zero).eq_iff,(smul_right_injective _ b.ne_zero).eq_iff]

include hi hm in
theorem represents_equalizer [DecidableEq F] [Group.IsPerfect S]
    (c : Coordinates F A) (b : List A) (hb : ∀ X, X ∈ rowSpan F b ↔ ∃ E, r E = X)
    (h : Covers r ρ S L) :
    Represents r (annihilator ρ S) (equalizer c b L) F := by
  intro X
  rw [equalizer_spec,hb]
  constructor
  · rintro ⟨⟨E,rfl⟩,he⟩
    refine ⟨E,rfl,(kills_iff_products ρ S E).mpr ?_⟩
    intro x hx y hy
    obtain ⟨U,hU,a,rfl⟩ := h.2 x hx
    obtain ⟨W,hW,b,rfl⟩ := h.2 y hy
    exact (read_products r hi hm E _ _ a b).mp (he _ hU _ hW)
  rintro ⟨E,rfl,he⟩
  refine ⟨⟨E,rfl⟩,?_⟩
  intro U hU W hW
  obtain ⟨x,hx,a,rfl⟩ := h.1 _ hU
  obtain ⟨y,hy,b,rfl⟩ := h.1 _ hW
  exact (read_products r hi hm E _ _ a b).mpr ((kills_iff_products ρ S E).mp he x hx y hy)

end

variable {W : Type} [AddCommGroup W] [Module K W] [DecidableEq F]
    (c : Coordinates F A) (J : List A) (q : V →ₗ[K] W) (hq : Function.Surjective q)

include hi hm hq in
theorem local_projector (h : Represents r q.ker J F) :
    ∃ E, r E = projector c J ∧ (∀ v, q (E v) = q v) ∧ (∀ v, q v = 0 → E v = 0) := by
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  let T := s.comp q
  have ht (v : V) : q (T v) = q v := LinearMap.congr_fun hs (q v)
  have hT : r T ∈ rowSpan F J :=
    (h _).mpr ⟨T,rfl,fun v hv => (congrArg s (LinearMap.mem_ker.mp hv)).trans (map_zero s)⟩
  have hx : ∀ X ∈ rowSpan F J, X * r T = X := by
    intro X hX
    obtain ⟨U,rfl,hU⟩ := (h _).mp hX
    rw [← hm]
    apply congrArg r
    apply LinearMap.ext
    intro v
    change U (T v) = U v
    rw [← sub_eq_zero,← map_sub]
    exact hU _ (LinearMap.mem_ker.mpr (by rw [map_sub,ht,sub_self]))
  obtain ⟨hp,he⟩ := projector_spec c J ⟨_,hT,hx⟩
  obtain ⟨E,hE,hk⟩ := (h _).mp hp
  refine ⟨E,hE,?_,hk⟩
  have hte : T * E = T := hi (by rw [hm,hE,he _ hT])
  intro v
  exact (ht (E v)).symm.trans ((congrArg q (LinearMap.congr_fun hte v)).trans (ht v))

include hi hm in
theorem projector_nonzero (hz : r 0 = 0) (D : Submodule K V) (h : Represents r D J F) :
    projector c J ≠ 0 ↔ ∃ v, v ∉ D := by
  obtain ⟨E,hE,he,hk⟩ := local_projector r hi hm c J D.mkQ D.mkQ_surjective
    (by rwa [Submodule.ker_mkQ])
  rw [← hE,← hz,Ne,hi.eq_iff]
  constructor
  · intro hn
    by_contra! hall
    exact hn (LinearMap.ext fun v => hk v (Submodule.Quotient.mk_eq_zero D |>.mpr (hall v)))
  rintro ⟨v,hv⟩ h0
  apply hv
  apply (Submodule.Quotient.mk_eq_zero D).mp
  have e := he v
  rw [h0,LinearMap.zero_apply,map_zero] at e
  exact e.symm

end GI.FiniteAlgebra.Partial
