module

public import GITheory.LogSquared.Exceptional.RootAction

@[expose] public section

/-!
# Characterizing the simple reflections by their single inversion
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

variable {G ι : Type*} [Group G] (D : Datum G ι)
/-- Only the signed action and simple reflections are used once cells are available. -/
structure Walls : Prop extends D.ActionLaws where
  simple_pos : ∀ i : D.simple, D.pos i
  flip : ∀ i : D.simple, D.σ (D.rep i) i = D.neg i
  preserve : ∀ (i : D.simple) (j : ι), D.pos j → j ≠ i → D.pos (D.σ (D.rep i) j)

theorem walls_of_laws (l : D.Laws) : Walls D :=
  ⟨D.action_laws l,l.simple_pos,l.flip,l.preserve⟩

variable (h : Walls D)

def Descent : Prop := ∀ n : D.N, (∀ i : D.simple, D.pos (D.σ n i)) → n.val ∈ D.H

include h in
theorem flip_back (i : D.simple) : D.σ (D.rep i) (D.neg i) = i.val := by
  rw [h.perm_neg,h.flip,h.involutive]

include h in
theorem reflected (i : D.simple) (n : D.N) (hf : ¬ D.pos (D.σ n i))
    (hp : ∀ j, D.pos j → j ≠ i → D.pos (D.σ n j)) :
    D.σ n = D.σ (D.rep i) := by
  have he := h.stabilizer (n * D.rep i) (by
    intro j hj
    rw [map_mul,Equiv.Perm.mul_apply]
    by_cases e : j = i.val
    · rw [e,h.flip,h.perm_neg,h.sign]
      exact hf
    apply hp _ (h.preserve i j hj e)
    intro h'
    have hh := (D.σ (D.rep i)).injective (h'.trans (flip_back D h i).symm)
    exact (h.sign i).mp (hh ▸ hj) (h.simple_pos i))
  have e : D.σ n * D.σ (D.rep i) = 1 := by rw [← map_mul]; exact (h.kernel _).mpr he
  have hh : D.σ (D.rep i) * D.σ (D.rep i) = 1 := by
    rw [← map_mul]
    apply (h.kernel _).mpr
    apply h.stabilizer
    intro j hj
    rw [map_mul,Equiv.Perm.mul_apply]
    by_cases eq : j = i.val
    · rw [eq,h.flip,flip_back D h]
      exact h.simple_pos i
    apply h.preserve i _ (h.preserve i j hj eq)
    intro eq'
    have hf := (D.σ (D.rep i)).injective (eq'.trans (flip_back D h i).symm)
    exact (h.sign i).mp (hf ▸ hj) (h.simple_pos i)
  exact mul_right_cancel (e.trans hh.symm)

include h in
theorem single_inversion (hd : Descent D) (n : D.N) (x : ι) (hf : ¬ D.pos (D.σ n x))
    (hp : ∀ j, D.pos j → j ≠ x → D.pos (D.σ n j)) (hx : D.pos x) :
    ∃ i : D.simple, x = i.val ∧ D.σ n = D.σ (D.rep i) := by
  by_cases hi : x ∈ D.simple
  · exact ⟨⟨x,hi⟩,rfl,reflected D h _ n hf hp⟩
  have hn := hd n fun i => hp i (h.simple_pos i) (fun e => hi (e ▸ i.property))
  rw [(h.kernel n).mpr hn,Equiv.Perm.one_apply] at hf
  exact (hf hx).elim

end GI.LogSquared.Exceptional
end

