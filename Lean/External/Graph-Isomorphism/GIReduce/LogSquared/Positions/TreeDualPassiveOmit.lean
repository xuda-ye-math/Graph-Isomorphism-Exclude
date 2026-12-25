module

public import GIReduce.LogSquared.Positions.TreeDualPassiveImage

@[expose] public section

/-!
# Omit precisely the width-zero terms without losing any group element
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function
variable {p r : ℕ} {I : Type} (B : I → PassiveFactor p r)

abbrev Supported := {i // 0 < passiveWidth (B i)}

def omitZero : (∀ i, (B i).G) →* ∀ i : Supported B, (B i.val).G :=
  MonoidHom.pi fun i => Pi.evalMonoidHom _ i.val

theorem omitZero_injective : Injective (omitZero B) := by
  intro x y he
  funext i
  by_cases h : 0 < passiveWidth (B i)
  · exact congrFun he ⟨i,h⟩
  have := empty_factor (B i) (Nat.eq_zero_of_not_pos h)
  exact Subsingleton.elim _ _

theorem omitZero_onto : Surjective (omitZero B) := by
  classical
  intro x
  refine ⟨fun i => if h : 0 < passiveWidth (B i) then x ⟨i,h⟩ else 1,?_⟩
  funext i
  exact dite_eq_left i.property

theorem supported_mass [Fintype I] [Fintype (Supported B)] :
    (∑ i : Supported B, passiveWidth (B i.val)) = ∑ i, passiveWidth (B i) := by
  classical
  let u := Finset.univ.filter fun i => 0 < passiveWidth (B i)
  rw [← Finset.sum_subtype u (p := fun i => 0 < passiveWidth (B i))
    (fun i => by simp [u]) (fun i => passiveWidth (B i))]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  exact Nat.eq_zero_of_not_pos (fun hp => hn (Finset.mem_filter.mpr ⟨hi,hp⟩))

theorem supported_count [Fintype I] [Fintype (Supported B)] :
    Fintype.card (Supported B) ≤ ∑ i, passiveWidth (B i) := by
  rw [← supported_mass B,← Finset.card_univ]
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (f := fun _ : Supported B => 1) (g := fun i => passiveWidth (B i.val))
    (fun i _ => i.property))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

