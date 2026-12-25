module

public import GITheory.LogSquared.Models.Shape

@[expose] public section

/-!
# A short nonidentity conjugacy class

Searching the listed elements for a short class avoids a separate
enumeration of small generating sets for maximal subgroups.
-/

set_option autoImplicit false
namespace GI.LogSquared.ShortClass
open Matrix GI.ClassicalGroup GI.Simple GI.LogSquared.Models
open scoped MatrixGroups

variable {T : Type} [Group T] [Finite T] [Nontrivial T] {d : ℕ}

def Has (T : Type) [Group T] (n : ℕ) :=
  ∃ t : T, t ≠ 1 ∧ (conjugatesOf t).ncard ≤ n

theorem linear (h : ProjectiveLinear.{0,0} T) (hd : EmbedsSym d T) : Has T (d^64) := by
  obtain ⟨n,F,_,_,⟨e⟩⟩ := h
  have he : EmbedsSym d PSL(n+2,F) := by
    obtain ⟨f,hf⟩ := hd
    exact ⟨f.comp e.toMonoidHom,hf.comp e.injective⟩
  let q := LinearRoot.proj (Fin (n+2)) F
  have hk : q.ker ≤ Subgroup.center _ := (QuotientGroup.ker_mk' _).le
  have hij : (0 : Fin (n+2)) ≠ 1 := by simp
  let t := SpecialLinearGroup.transvection hij (1:F)
  have ht : q t ≠ 1 := root_ne (MonoidHom.id _) Function.injective_id q hk hij
  refine ⟨e (q t),(map_ne_one_iff e e.injective).mpr ht,?_⟩
  rw [← class_image e,Set.ncard_image_of_injective _ e.injective]
  have hs : conjugatesOf (q t) ⊆ LinearRoot.rankOne (Fin (n+2)) F := by
    intro y hy
    obtain ⟨g,rfl⟩ := isConj_iff.mp hy
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center _) g
    have hx := LinearRoot.conj_rankOne hij (1:F) x⁻¹
    rw [inv_inv,map_mul,map_mul,map_inv] at hx
    exact hx
  refine (Set.ncard_le_ncard hs).trans (LinearRoot.rankOne_size.trans ?_)
  rw [Nat.card_fin,pow_mul,pow_add]
  have hq := square_field hd he.projective_field_size
  have hu := Nat.mul_le_mul (LinearRoot.degree he) (Nat.pow_le_pow_left hq 2)
  refine (Nat.pow_le_pow_left hu 2).trans ?_
  rw [← pow_mul,← pow_succ',← pow_mul]
  exact Nat.pow_le_pow_right (by have := hd.two_le; omega) (by decide)

theorem symplectic (h : ProjectiveSymplectic.{0,0} T) (hd : EmbedsSym d T) :
    Has T (d^64) := by
  obtain ⟨F,E,_,_,_,_,_,ℓ,q,hl,hq,hk⟩ := h.cover
  have hf := LinearRoot.central _ (Symplectic.injective ℓ) q hk
  have hE := (hd.field_size hf (by decide)).trans (double_degree hd)
  let t := Symplectic.transvection ℓ (1,0)
  refine ⟨q t,fun he => Symplectic.noncentral hl (hk he),?_⟩
  have hs : conjugatesOf (q t) ⊆ Set.range (fun v => q (Symplectic.transvection ℓ v)) := by
    intro y hy
    obtain ⟨g,rfl⟩ := isConj_iff.mp hy
    obtain ⟨x,rfl⟩ := hq g
    exact ⟨x.val (1,0),by simp only [← Symplectic.conjugate,map_mul,map_inv,t]⟩
  refine (Set.ncard_le_ncard hs).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.finite_univ)).trans ?_
  rw [Set.ncard_univ,Nat.card_prod,← sq]
  refine (Nat.pow_le_pow_left hE 2).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by have := hd.two_le; omega) (by decide)

end GI.LogSquared.ShortClass
