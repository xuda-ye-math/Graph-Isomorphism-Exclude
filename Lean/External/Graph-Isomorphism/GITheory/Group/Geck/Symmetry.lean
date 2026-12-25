module

public import GITheory.Group.Geck.Diagram

@[expose] public section

/-!
# Simultaneous diagram and field symmetry of the generators

The diagram relabels the coordinates while the field automorphism
acts on each coefficient. The formulas for both signs intertwine.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base}

namespace Diagram
variable (D : Diagram b) {E : Type*} [Field E] (τ : E ≃+* E)

def action : Equiv.Perm (Index b → E) :=
  (Equiv.sumCongr D.base D.root).arrowCongr τ.toEquiv

theorem action_left (x : Index b → E) (i : b.support) :
    D.action τ x (.inl (D.base i)) = τ (x (.inl i)) := by
  simp [action]

theorem action_right (x : Index b → E) (j : ι) :
    D.action τ x (.inr (D.root j)) = τ (x (.inr j)) := by
  simp [action]

theorem action_flip (x : Index b → E) :
    D.action τ (flip b E x) = flip b E (D.action τ x) := by
  funext k
  cases k with
  | inl i =>
    obtain ⟨i,rfl⟩ := D.base.surjective i
    rw [flip_left,action_left,action_left,flip_left]
  | inr k =>
    obtain ⟨k,rfl⟩ := D.root.surjective k
    rw [flip_right,D.reflect,action_right,action_right,flip_right]

theorem total_map (i : b.support) (x : Index b → E) :
    total (D.base i) (D.action τ x) = τ (total i x) := by
  unfold total
  rw [← D.base.sum_comp,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [D.cartan,action_left,map_mul,map_intCast]

variable [Fintype ι] [P.IsReduced]

theorem translate_map (i : b.support) (a : E) (x : Index b → E) (k : ι) :
    translate (D.base i) (τ a) (D.action τ x) (D.root k) = τ (translate i a x k) := by
  simp only [translate,D.base_val,D.bot,D.prev_map,action_right,map_add,map_mul,map_pow,map_natCast]

theorem action_positive (i : b.support) (a : E) (x : Index b → E) :
    D.action τ (positive i a x) = positive (D.base i) (τ a) (D.action τ x) := by
  classical
  change D.action τ (step i a x) = step (D.base i) (τ a) (D.action τ x)
  funext k
  cases k with
  | inl j =>
    obtain ⟨j,rfl⟩ := D.base.surjective j
    rw [action_left,step,step]
    simp only [D.base_val,D.reflect,D.action_left,D.action_right,
      apply_ite τ,map_add,map_mul]
    exact if_congr D.base.injective.eq_iff.symm rfl rfl
  | inr k =>
    obtain ⟨k,rfl⟩ := D.root.surjective k
    rw [action_right,step,step]
    simp only [D.translate_map,D.total_map,D.base_val,D.reflect,
      D.action_right,apply_ite τ,map_add,map_mul,map_pow]
    exact if_congr D.root.injective.eq_iff.symm rfl rfl

theorem action_negative (i : b.support) (a : E) (x : Index b → E) :
    D.action τ (negative i a x) = negative (D.base i) (τ a) (D.action τ x) := by
  simp only [negative,mul_apply_eq_comp,D.action_flip,D.action_positive]

end Diagram
end GI.Geck
end
