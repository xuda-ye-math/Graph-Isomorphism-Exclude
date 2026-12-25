module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Motion
public import GIReduce.Abelian.Preliminary.Quartic.Count.Admissible

@[expose] public section

/-!
# An aggregate display with a charge to the sum of the weights

Choose an admissible row of minimum weight. Transport its small marks
to every row, then use all the marks together. Uniformity of the
groups suffices, even if their supplied numerical weights vary.
-/

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Faithful Match

variable {G Q I : Type} [Group G] [Group Q] [Fintype I] {K : I → Type}
    [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}
    [∀ i, (E i).Normal] {d a k : ℕ} {v : I → ℕ}

theorem minimum (v : I → ℕ) (i : I) :
    ∃ δ, Fintype.card I * v δ ≤ total v := by
  obtain ⟨δ,_,hδ⟩ := Finset.exists_min_image Finset.univ v
    (show (Finset.univ : Finset I).Nonempty from ⟨i,Finset.mem_univ _⟩)
  have h := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => v δ) (g := v) hδ
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,total] using
    (show ∃ i, (∑ _ : I, v i) ≤ ∑ j : I, v j from ⟨δ,h⟩)

theorem display (m : Moves π e) (hp : Function.Surjective π)
    (ha : ∀ i, Heavy.Accept (E i)) (hg : GammaHat d G)
    (ord : Simple.ExceptionalOrder.{0} d a) (i : I) (ht : ∀ i, Nontrivial (K i))
    (l : ∀ i j, Nonempty (K i ≃* K j)) (u : I ≃ Fin k)
    (adm : ∀ i, Admissible (K i) (v i)) :
    ∃ w, 2 * (k * w) ≤ total v * (Scales.mk d).P ^ (33 + a) ∧
      Nonempty (Motion π e E u w) := by
  classical
  obtain ⟨δ,hδ⟩ := minimum v i
  let f := (Pi.evalMonoidHom K δ).comp e.toMonoidHom
  have hf : Function.Surjective f := fun t => ⟨e.symm (Pi.mulSingle δ t),by simp [f]⟩
  obtain ⟨w,hw,ρ,hρ⟩ := (ha δ).marks_admissible ord
    (GammaHat.of_surjective f hf (hg.subgroup π.ker)) (adm δ)
  let M : Common π e (K δ) := ⟨m,fun i => (l i δ).some,ht δ⟩
  refine ⟨w,?_,⟨M.indices hp u,M.letters ρ u,M.owner_action hp ρ u,fun x j => ?_⟩⟩
  · rw [mul_left_comm]
    apply (Nat.mul_le_mul_left _ hw).trans
    rw [← mul_assoc]
    have hk : Fintype.card I = k := (Fintype.card_congr u).trans (Fintype.card_fin _)
    exact Nat.mul_le_mul_right _ (hk ▸ hδ)
  rw [M.letters_fixed,hρ,← Direct.transport (ha j) (ha δ) (M.coord j)]
  constructor
  · rintro ⟨y,hy,hh⟩
    have h : y = e x j := (M.coord j).injective hh
    exact h ▸ hy
  exact fun h => ⟨_,h,rfl⟩

end GI.Abelian.Preliminary.GeneralPair
