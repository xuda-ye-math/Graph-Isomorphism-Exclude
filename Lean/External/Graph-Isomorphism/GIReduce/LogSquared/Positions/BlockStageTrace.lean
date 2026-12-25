module

public import GIReduce.LogSquared.Positions.BlockStage

@[expose] public section

/-!
# Actual requests in the section phase, including early failure
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

variable {k G : Type} [Field k] [Group G] [Module k Z]

namespace Cover
variable (U : Cover A k G Z) [Algebra k A] [IsScalarTower k A Z]

open BudgetTest GI.FiniteAlgebra.Transport
variable [Finite G] [FiniteDimensional k Z] (hb : U.Stable B)
    (hx : X ⊔ B = ⊤) (hy : Y ⊔ B = ⊤) {x : Z} (hgen : X = Submodule.span A {x})
    {mem : List G → G → Bool} (hm : MembershipSpec mem)

variable (service : ∀ q : Job k G B X, Reply q)

variable (hk : Ring.jacobson A • B = ⊥)
    (r : Stack.Reply {g | (U.quotient (C := cut B) (U.stable_cut hb)).move
      (slice B X) g = slice B Y})

def trace (hx : X ⊔ B = ⊤) (hy : Y ⊔ B = ⊤) (hgen : X = Submodule.span A {x})
    (hm : MembershipSpec mem) (hk : Ring.jacobson A • B = ⊥) :=
  ((U.finish hb hx hy hgen hm hk r).requests service).map loadDim

theorem trace_eq : U.trace hb service r hx hy hgen hm hk =
    if r.answer.isSome then
      if height k (below B X) = 0 then [] else [height k (below B X)+1]
    else [] := by
  unfold trace finish
  split
  · rename_i he
    conv => rhs; rw [he]
    rfl
  · rename_i c he
    conv => rhs; rw [he]
    exact U.advance_count hb hx hy hgen hm service c _

open FrameTree.Levels

theorem trace_price :
    squares (U.trace hb service r hx hy hgen hm hk) ≤ 4*(finrank k B)^2 ∧
    ∀ n ∈ U.trace hb service r hx hy hgen hm hk, n ≤ finrank k Z := by
  rw [U.trace_eq]
  split
  · obtain ⟨ha,hh⟩ := height_le k (below B X) _ (generator hx hgen)
    split
    · exact ⟨Nat.zero_le _,by simp⟩
    · rename_i he
      have hpos := hh (Nat.pos_of_ne_zero he)
      have he' : height k (below B X)+1 ≤ 2*finrank k B := by omega
      constructor
      · change (height k (below B X)+1)^2 + 0 ≤ _
        rw [add_zero]
        exact (Nat.pow_le_pow_left he' 2).trans_eq (by ring)
      · simpa using (show height k (below B X)+1 ≤ finrank k Z by omega)
  · exact ⟨Nat.zero_le _,by simp⟩

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

