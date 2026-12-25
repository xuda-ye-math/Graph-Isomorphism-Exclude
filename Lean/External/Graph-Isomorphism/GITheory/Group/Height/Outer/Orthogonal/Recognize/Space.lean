module

public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Split
public import GITheory.Group.Height.Outer.Orthogonal.Center

@[expose] public section

/-!
# The singular space attached to an abelian image

An automorphism stabilizing the projected Sylow group gives a lifted
subgroup A inside the chosen Sylow group S. The singular part of the
radical of its fixed space contains the first axis, by applying the
p-group fixed-point argument to the perpendicular of that space.
-/

namespace GI.Height.OuterBudget.Quad.Recognize

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z] {R : QuadraticForm F Z}

variable [Finite F] [Finite Z] (hr : Regular R) {S A P : Subgroup (Omega R)}

abbrev space (A : Subgroup (Omega R)) := singular (modelQ R) (fixedSpace A)

omit [Finite F] [Finite Z] in
theorem space_stable (hn : P ≤ Subgroup.normalizer (A : Set (Omega R))) :
    Stable P (space A) := (stable_fixed hn).singular (respects R)

omit [Finite F] [Finite Z] in
theorem fixed_proper (ha : A ≠ ⊥) : fixedSpace A ≠ ⊤ := by
  intro he
  apply ha
  apply bot_unique
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have hx : x ∈ fixedSpace A := he.symm ▸ Submodule.mem_top
  exact hx g hg

theorem space_axis (hp : IsPGroup (ringChar F) S) (hh : H hr ≤ S)
    (ha : A ≤ S) (ha' : A ≠ ⊥) (hn : S ≤ Subgroup.normalizer (A : Set (Omega R))) :
    left F Z ∈ space A := by
  have he : left F Z ∈ fixedSpace A := fun g hg => sylow_axis hr hp hh g (ha hg)
  have hb : perp (modelQ R) (fixedSpace A) ≠ ⊥ := by
    intro h
    apply fixed_proper ha'
    rw [← double_perp hr (fixedSpace A),h,perp,LinearMap.BilinForm.orthogonal_bot]
  have hv := (line_of_stable hr hp hh ((stable_fixed hn).perpendicular (respects R)) hb).1
  exact ⟨he,hv,by simp [modelQ_apply,form,left]⟩

omit [Finite F] [Finite Z] in
theorem holds [Fact (ringChar F).Prime] (hn : P ≤ Subgroup.normalizer (A : Set (Omega R)))
    (hm : ∀ M : Subgroup (Omega R), IsPGroup (ringChar F) M →
      P ≤ Subgroup.normalizer (M : Set (Omega R)) → M ≤ A) :
    flag (Omega R) (modelQ R) (space A) ≤ A :=
  hm _ flag_pgroup ((space_stable hn).normalizes (respects R))

theorem dichotomy [Fact (ringChar F).Prime] (hp : IsPGroup (ringChar F) S) (hh : H hr ≤ S)
    (hs : S ≤ P) (ha : A ≤ S) (ha' : A ≠ ⊥)
    (hn : P ≤ Subgroup.normalizer (A : Set (Omega R)))
    (hm : ∀ M : Subgroup (Omega R), IsPGroup (ringChar F) M →
      P ≤ Subgroup.normalizer (M : Set (Omega R)) → M ≤ A)
    (hc : ∀ g ∈ A, ∀ k ∈ A, g*k = k*g) :
    H hr ≤ A ∨
      Full (modelQ R) (space A) ∧ A = flag (Omega R) (modelQ R) (space A) := by
  have hf := holds hn hm
  have he := space_axis hr hp hh ha ha' (hs.trans hn)
  rcases line_or_full hr (D := space A) (fun _ hx => hx.2.2) he
    (fun g hg k hk => hc _ (hf hg) _ (hf hk)) with hl|hl
  · left
    rwa [hl,line_flag hr] at hf
  exact Or.inr ⟨hl,le_antisymm
    (fun g hg => hl.flag_fixed (respects R) g (fun x hx => hx.1 g hg)) hf⟩

end GI.Height.OuterBudget.Quad.Recognize
