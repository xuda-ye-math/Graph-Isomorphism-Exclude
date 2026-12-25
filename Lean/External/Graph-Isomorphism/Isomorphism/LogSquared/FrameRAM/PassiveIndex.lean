module

public import Isomorphism.LogSquared.FrameRAM.PassiveEndpoint

@[expose] public section

/-! # Finish by direct enumeration when the total passive product fits the allowance -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}
open GI.LogSquared.Wide.Wire.CoordinatePlay

theorem Data.explicit (h : Data Γ a) {cap : α → ℕ} (b : Num Γ cap)
    (order : ∀ i, Nat.card (a i).H ≤ cap i) : Solved Γ a := by
  have eq (i : α) : listGroup ([] : List (a i).H) = ⊥ := by simp [listGroup]
  refine h.smallIndex (fun _ => []) ?_ ?_ b ?_
  · intro i
    rw [eq]
    infer_instance
  · exact Word.const _ (Codec.nat.put 0)
  · intro i
    rw [eq,Subgroup.index_bot]
    exact order i

open DualAxis
namespace PassiveView
variable {v : Node} {r W : ℕ} (b : PassiveView v r W)

theorem product_bound (hz : Subsingleton b.Z) :
    Nat.card v.H ≤ 2^(smallRate * (Passive.eighth r)^7 * W) := by
  let q := MonoidHom.pi b.action.factor
  have inj : Function.Injective q := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    exact Subgroup.mem_bot.mpr (b.action.joint x (Equiv.ext fun _ => hz.allEq _ _)
      (congrFun (MonoidHom.mem_ker.mp hx)))
  refine (Nat.card_le_card_of_injective q inj).trans ?_
  rw [Nat.card_pi]
  have hs (i : b.O) : Nat.card (b.B i).G ≤ 2^(smallRate * (Passive.eighth r)^7 * passiveWidth (b.B i)) :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (b.B i).order)
  refine (Finset.prod_le_prod (s := Finset.univ) (fun i _ => hs i)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum,← Finset.mul_sum]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ b.width)

end PassiveView

end Node

end GI.LogSquared.FrameRAM
end
