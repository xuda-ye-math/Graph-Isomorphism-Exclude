module

public import GITheory.Group.Height.Outer.Order.Middle
public import GITheory.Group.Height.Outer.PSU.Solvable

@[expose] public section

/-!
# Outer orders of projective special unitary groups

The ordered pair maps onto the outer group. The three counting stages
are the rank-one action, the two possible orientations, and the middle
determinant. The rank-one subgroup also bounds the field size in terms
of the faithful permutation degree.
-/

namespace GI.Height.OuterBudget.Unitary

open GI.Simple

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Nonempty ι] [Finite F]
    [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (q : SU ι F →* T) (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (SU ι F))
    {u : F} (hu : star u ≠ u)

include hq hk hu

theorem outer_count : Nat.card (Outer T) ≤ (Nat.card F)^2 * (2 * Nat.card F) := by
  obtain ⟨δ,hd,hs⟩ := Hermitian.skew hu
  obtain ⟨P,hp,hfix⟩ := plane_kernel q hd hs hk
  let f := (pair q δ hd hs).subtype.comp P.subtype
  let K := (fixesCoefficient q).comap f
  have ht (a : pair q δ hd hs) : (translations q).map a.val.toMonoidHom = translations q :=
    translations_preserved q hq hk hu a.val ((mem_pair q δ hd hs _).mp a.property).1
  have hi : K.index ≤ 2 :=
    orientation_index q f (fun a => plane_oriented q hk hu hd hs _ (hfix _ a.property) (ht _))
  refine (OuterOrder.card_onto _ (project_surjective q hq hk hu hd hs) P).trans
    (Nat.mul_le_mul hp ((OuterOrder.card_stage _ K).trans (Nat.mul_le_mul hi ?_)))
  let R (a : K) (x : F) : Prop :=
    ∃ g, ActsBy q (f a.val) g ∧ (LinearEquiv.det (block g) : F) = x
  apply OuterOrder.card_range _ R
  · intro a
    obtain ⟨g,hg⟩ := plane_isometric q hk hu hd hs _ (hfix _ a.val.property) (ht _) a.property
    exact ⟨_,g,hg,rfl⟩
  rintro a b x ⟨g,hg,h₁⟩ ⟨r,hr,h₂⟩
  exact same_determinant q hq hk hu hd hs hg hr (hfix _ a.val.property).2.1
    (hfix _ b.val.property).2.1 (Units.ext (h₁.trans h₂.symm))

theorem outer_degree {d : ℕ} (h : EmbedsSym d T) : Nat.card (Outer T) ≤ d^13 := by
  obtain ⟨δ,hd,hs⟩ := Hermitian.skew hu
  have he := h.field_size (LinearRoot.central _ (RankAction.plane_injective ι δ hd hs) q hk)
    (by decide)
  have hf : Nat.card F ≤ d^4 := by
    have h' : Nat.card (Hermitian.fixed F) ≤ d^2 :=
      he.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ h.two_le)
    exact (Hermitian.fixed_bound hu).trans
      ((Nat.pow_le_pow_left h' 2).trans_eq (by rw [← pow_mul]))
  refine (outer_count q hq hk hu).trans ?_
  rw [show 13 = 4*2+(1+4) by decide,pow_add d,pow_mul d,pow_add d,pow_one]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hf _) (Nat.mul_le_mul h.two_le hf)

end GI.Height.OuterBudget.Unitary

namespace GI.Simple

universe v

theorem ProjectiveUnitary.outer {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] {d : ℕ} (h : ProjectiveUnitary.{_,v} T) (hd : EmbedsSym d T) :
    Nat.card (Outer T) ≤ d^24 := by
  rcases h.linear_or_cover with hl|⟨n,F,_,_,_,q,⟨u,hu⟩,hq,hk⟩
  · exact hl.outer hd
  exact (Height.OuterBudget.Unitary.outer_degree q hq hk.le hu hd).trans
    (Nat.pow_le_pow_right (by have := hd.two_le; omega) (by decide : 13 ≤ 24))

end GI.Simple
