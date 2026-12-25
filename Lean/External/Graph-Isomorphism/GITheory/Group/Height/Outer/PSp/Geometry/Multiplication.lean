module

public import GITheory.Group.Height.Outer.PSp.Geometry.Uniform

@[expose] public section

/-!
# The common ratio map is multiplicative

A vector with three coordinates 1, b and a b gives multiplicativity.
All nonzero coordinates remain nonzero, so this test applies without
assuming the map is a bijection.
-/

namespace GI.Height.OuterBudget.Symp

variable {F ι : Type*} [Field F] {f : (ι → F) → (ι → F)} {σ : F → F}

structure Ratios (f : (ι → F) → (ι → F)) (σ : F → F) : Prop where
  chart : Chart f
  law : ∀ a i j, i ≠ j → Chart.Law f a (σ a) i j
  triple : ∃ i j k : ι, i ≠ j ∧ i ≠ k ∧ j ≠ k

theorem Chart.ratios [Fintype ι] [DecidableEq ι] (h : Chart f) (hd : 3 ≤ Fintype.card ι) :
    ∃ σ, Ratios f σ := by
  obtain ⟨σ,hs⟩ := h.uniform hd
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  obtain ⟨k,hik,hjk⟩ := fresh hd i j
  exact ⟨σ,h,hs,i,j,k,hij,hik,hjk⟩

namespace Ratios

variable (h : Ratios f σ)

include h

theorem one : σ 1 = 1 := by
  obtain ⟨i,j,_,hij,_⟩ := h.triple
  have he := (h.law 1 i j hij 1).mpr (by simp)
  rw [h.chart.ones,Pi.one_apply,Pi.one_apply,mul_one] at he
  exact he.symm

theorem zero_iff (a : F) : σ a = 0 ↔ a = 0 := by
  classical
  obtain ⟨i,j,_,hij,_⟩ := h.triple
  let x : ι → F := fun k => if k = i then 1 else a
  have hi : f x i ≠ 0 := (h.chart.nonzero _ _).mpr (by simp [x])
  have hj := (h.law a i j hij x).mpr (by simp [x,Ne.symm hij])
  have he := h.chart.zero x j
  rw [hj,mul_eq_zero,or_iff_left hi] at he
  simpa [x,Ne.symm hij] using he

theorem mul (a b : F) : σ (a*b) = σ a * σ b := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk⟩ := h.triple
  let x : ι → F := fun t => if t = i then 1 else if t = j then b else a*b
  have hi : f x i ≠ 0 := (h.chart.nonzero _ _).mpr (by simp [x])
  have h₁ := (h.law b i j hij x).mpr (by simp [x,Ne.symm hij])
  have h₂ := (h.law a j k hjk x).mpr
    (by simp [x,Ne.symm hij,Ne.symm hik,Ne.symm hjk])
  have h₃ := (h.law (a*b) i k hik x).mpr (by simp [x,Ne.symm hik,Ne.symm hjk])
  apply mul_right_cancel₀ hi
  rw [mul_assoc,← h₁,← h₂,h₃]

theorem scalar (x : ι → F) : ∃ a : F, a ≠ 0 ∧ f x = a • (σ ∘ x) := by
  by_cases hz : x = 0
  · subst x
    refine ⟨1,one_ne_zero,?_⟩
    funext i
    rw [one_smul,Function.comp_apply,Pi.zero_apply,(h.zero_iff _).mpr rfl]
    exact (h.chart.zero _ _).mpr rfl
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  change x i ≠ 0 at hi
  have hn := (h.chart.nonzero x i).mpr hi
  have hs : σ (x i) ≠ 0 := mt (h.zero_iff _).mp hi
  refine ⟨f x i / σ (x i),div_ne_zero hn hs,?_⟩
  funext j
  rw [Pi.smul_apply,Function.comp_apply,smul_eq_mul]
  by_cases hij : i = j
  · subst j
    exact (div_mul_cancel₀ _ hs).symm
  have hj := (h.law (x j / x i) i j hij x).mpr (div_mul_cancel₀ _ hi).symm
  have he : σ (x j) = σ (x j / x i) * σ (x i) := by rw [← h.mul,div_mul_cancel₀ _ hi]
  rw [hj,he,mul_left_comm,div_mul_cancel₀ _ hs]

end Ratios
end GI.Height.OuterBudget.Symp
