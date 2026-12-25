module

public import GIReduce.LogSquared.Positions.BlockAdvanceCount

@[expose] public section

/-!
# From a complete comparison of the two slices to a complete comparison in the original space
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

omit [Finite G] [FiniteDimensional k Z] in
include hk hx hy in
theorem read_slice :
    answers r.answer = {g | U.move (X ⊓ B) g = Y ⊓ B} := by
  rw [r.sound]
  exact Set.ext (U.slice_iff hb hk hx hy)

omit [Finite G] [FiniteDimensional k Z] in
include hk hx hy in
theorem stop (he : r.answer = none) : (∅ : Set G) = {g | U.move X g = Y} := by
  have hn := U.read_slice hb hx hy hk r
  rw [he] at hn
  symm
  apply Set.eq_empty_of_forall_notMem
  intro g hg
  have hh : g ∈ {g | U.move (X ⊓ B) g = Y ⊓ B} := by
    rw [Set.mem_ofPred_eq,U.move_inf,show U.move X g = Y from hg,hb g]
  rw [← hn] at hh
  exact hh

include hx hy hgen hm hk in
def finish : Query (Reply (k := k) (G := G) (B := B) (X := X))
    (Stack.Reply {g | U.move X g = Y}) :=
  match he : r.answer with
  | none => .done ⟨none,U.stop hb hx hy hk r he,by simp [BudgetTest.Short]⟩
  | some c => U.advance hb hx hy hgen hm c (by
      have hs := U.read_slice hb hx hy hk r
      rw [he] at hs
      exact hs)

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

