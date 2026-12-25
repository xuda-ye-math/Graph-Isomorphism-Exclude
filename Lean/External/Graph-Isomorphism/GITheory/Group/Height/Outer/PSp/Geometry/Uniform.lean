module

public import GITheory.Group.Height.Outer.PSp.Geometry.Ratio

@[expose] public section

/-!
# One common ratio map

The image ratio is unchanged if either coordinate of the comparison
changes. A third coordinate allows passage between any two ordered
pairs of distinct coordinates.
-/

namespace GI.Height.OuterBudget.Symp.Chart

variable {F ι : Type*} [Field F] {f : (ι → F) → (ι → F)}
    {a b : F} {i j k : ι}

def Law (f : (ι → F) → (ι → F)) (a b : F) (i j : ι) : Prop :=
  ∀ x, f x j = b * f x i ↔ x j = a * x i

variable [Fintype ι] [DecidableEq ι] (h : Chart f)

include h

theorem Law.end_at (r : Law f a b i j) (hij : i ≠ j) (hik : i ≠ k) :
    Law f a b i k := by
  obtain ⟨c,hc⟩ := h.ratio hik a
  let v := fun t => if t = i then 1 else a
  have hj := (r v).mpr (by simp [v,Ne.symm hij])
  have hk := (hc v).mpr (by simp [v,Ne.symm hik])
  have he := (h.same v j k).mpr (by simp [v,Ne.symm hij,Ne.symm hik])
  rw [hj,hk] at he
  have hb := mul_right_cancel₀ ((h.nonzero v i).mpr (by simp [v])) he
  exact hb.symm ▸ hc

theorem Law.start_at (r : Law f a b i j) (hij : i ≠ j) (hkj : k ≠ j) :
    Law f a b k j := by
  obtain ⟨c,hc⟩ := h.ratio hkj a
  let v := fun t => if t = j then a else 1
  have hi := (r v).mpr (by simp [v,hij])
  have hk := (hc v).mpr (by simp [v,hkj])
  have he := (h.same v i k).mpr (by simp [v,hij,hkj])
  rw [he] at hi
  have hb := mul_right_cancel₀ ((h.nonzero v k).mpr (by simp [v,hkj])) (hi.symm.trans hk)
  exact hb.symm ▸ hc

omit h in
theorem fresh (hd : 3 ≤ Fintype.card ι) (i j : ι) : ∃ k, i ≠ k ∧ j ≠ k := by
  by_contra! hc
  have hs : (Finset.univ : Finset ι) ⊆ {i,j} := by
    intro k _
    by_cases hi : i = k
    · simp [hi]
    simp [hc k hi]
  have hu := Finset.card_le_card hs
  rw [Finset.card_univ] at hu
  have hl := Finset.card_insert_le i ({j} : Finset ι)
  rw [Finset.card_singleton] at hl
  omega

theorem uniform (hd : 3 ≤ Fintype.card ι) :
    ∃ σ : F → F, ∀ a i j, i ≠ j → Law f a (σ a) i j := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  choose σ hs using h.ratio hij
  refine ⟨σ,fun a u v huv => ?_⟩
  obtain ⟨k,hik,huk⟩ := fresh hd i u
  have h1 := Law.end_at h (hs a) hij hik
  have h2 := Law.start_at h h1 hik huk
  exact Law.end_at h h2 huk huv

end GI.Height.OuterBudget.Symp.Chart
