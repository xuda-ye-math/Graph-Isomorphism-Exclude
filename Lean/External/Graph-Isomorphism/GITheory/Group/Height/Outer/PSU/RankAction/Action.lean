module

public import GITheory.Group.Height.Outer.PSU.RankAction.Projective

@[expose] public section

/-!
# Coefficients of opposite roots in a central image

An ambient automorphism preserving the two root groups preserves the
image of SL₂. Its action on the projective quotient determines both
root coefficients. The second derived subgroup therefore fixes every
element of the image, including its center.
-/

noncomputable section

namespace GI.Height.OuterBudget.Unitary.RankAction

open Matrix GI.LinearRoot
open scoped MatrixGroups

variable {k T : Type*} [Field k] [Group T]

def upper (x : k) : SL(2,k) :=
  SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) x

def lower (x : k) : SL(2,k) :=
  SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) x

theorem root_induction (P : SL(2,k) → Prop)
    (hu : ∀ x, P (upper x)) (hl : ∀ x, P (lower x))
    (hm : ∀ g h, P g → P h → P (g*h)) (g : SL(2,k)) : P g := by
  apply SL2.transvection_induction P _ hm g
  intro i j hij x
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hu x
  · exact hl x
  · exact (hij rfl).elim

variable [Finite k] (p : SL(2,k) →* T) (hp : p.ker ≤ Subgroup.center SL(2,k))
  (U : Subgroup (MulAut T))
  (hu : ∀ a : U, ∀ x : k, ∃ y : k, a.val (p (upper x)) = p (upper y))
  (hl : ∀ a : U, ∀ x : k, ∃ y : k, a.val (p (lower x)) = p (lower y))

include hp hu hl in
theorem coefficient_action :
    ∃ f : U →* RankTwo.pair k, ∀ a : U, ∀ x : k,
      a.val (p (upper x)) = p (upper (RankTwo.first (f a) x)) ∧
      a.val (p (lower x)) = p (lower (RankTwo.second (f a) x)) := by
  have stable (a : U) : ∀ x ∈ p.range, a.val x ∈ p.range := by
    rintro _ ⟨g,rfl⟩
    apply root_induction (fun b => a.val (p b) ∈ p.range) _ _ _ g
    · intro x
      obtain ⟨y,hy⟩ := hu a x
      exact ⟨_,hy.symm⟩
    · intro x
      obtain ⟨y,hy⟩ := hl a x
      exact ⟨_,hy.symm⟩
    intro b c hb hc
    rw [map_mul,map_mul]
    exact p.range.mul_mem hb hc
  choose d hd using fun a : U => descend p hp a.val (stable a) (stable a⁻¹)
  have pair_mem (a : U) : RankTwo.Preserves (d a) := by
    constructor
    · intro x
      obtain ⟨y,hy⟩ := hu a x
      exact ⟨y,hd a _ _ hy⟩
    intro x
    obtain ⟨y,hy⟩ := hl a x
    exact ⟨y,hd a _ _ hy⟩
  let f : U → RankTwo.pair k := fun a => ⟨d a,pair_mem a⟩
  have coeff (a : U) (x : k) :
      a.val (p (upper x)) = p (upper (RankTwo.first (f a) x)) ∧
      a.val (p (lower x)) = p (lower (RankTwo.second (f a) x)) := by
    obtain ⟨y,hy⟩ := hu a x
    obtain ⟨z,hz⟩ := hl a x
    have h₁ : RankTwo.first (f a) x = y :=
      RankTwo.upper_injective ((RankTwo.on_upper (f a) x).symm.trans (hd a _ _ hy))
    have h₂ : RankTwo.second (f a) x = z :=
      RankTwo.lower_injective ((RankTwo.on_lower (f a) x).symm.trans (hd a _ _ hz))
    rw [h₁,h₂]
    exact ⟨hy,hz⟩
  refine ⟨MonoidHom.mk' f ?_,coeff⟩
  intro a b
  apply RankTwo.first_ext
  intro x
  rw [RankTwo.first_mul]
  apply RankTwo.upper_injective
  rw [← RankTwo.on_upper]
  apply hd (a*b)
  change a.val (b.val (p (upper x))) = _
  rw [(coeff b x).1,(coeff a _).1]
  rfl

include hp hu hl in
theorem derived_fixed (a : U) (ha : a ∈ Subgroup.derivedSeries U 2) (g : SL(2,k)) :
    a.val (p g) = p g := by
  obtain ⟨f,hf⟩ := coefficient_action p hp U hu hl
  have h : f a ∈ Subgroup.derivedSeries (RankTwo.pair k) 2 :=
    Subgroup.map_derivedSeries_le_derivedSeries f 2 ⟨a,ha,rfl⟩
  rw [RankTwo.pair_derived,Subgroup.mem_bot] at h
  apply root_induction (fun b => a.val (p b) = p b) _ _ _ g
  · intro x
    have he := RankTwo.on_upper (f a) x
    rw [h] at he
    rw [(hf a x).1,h,← RankTwo.upper_injective he]
  · intro x
    have he := RankTwo.on_lower (f a) x
    rw [h] at he
    rw [(hf a x).2,h,← RankTwo.lower_injective he]
  intro b c hb hc
  rw [map_mul,map_mul,hb,hc]

end GI.Height.OuterBudget.Unitary.RankAction
