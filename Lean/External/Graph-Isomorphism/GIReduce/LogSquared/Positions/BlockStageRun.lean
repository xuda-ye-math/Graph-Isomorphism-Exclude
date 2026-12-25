module

public import GIReduce.LogSquared.Positions.BlockPhases

@[expose] public section

/-!
# A single grade joins the slice and section comparisons without guessing the list of calls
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

variable (hk : Ring.jacobson A • B = ⊥)
    {J : Type} {P : J → Type}
    (first : Query P (Stack.Reply {g | (U.quotient (C := cut B) (U.stable_cut hb)).move
      (slice B X) g = slice B Y}))
    (f : ∀ i, Phases.Answer P (Reply (k := k) (G := G) (B := B) (X := X)) i)
    (d : J → ℕ)

include hx hy hgen hm hk in
def runGrade := Phases.both first (U.finish hb hx hy hgen hm hk)

theorem grade_trace :
    ((U.runGrade hb hx hy hgen hm hk first).requests f).map (Sum.elim d loadDim) =
    (first.requests (Phases.left f)).map d ++
      U.trace hb (Phases.right f) (first.run (Phases.left f)) hx hy hgen hm hk :=
  Phases.price _ _ _ _ _

open FrameTree.Levels

theorem grade_price {b : ℕ} (hs :
    squares ((first.requests (Phases.left f)).map d) ≤ b * (finrank k B)^2)
    (hn : ∀ n ∈ (first.requests (Phases.left f)).map d, n ≤ finrank k B) :
    let ds := ((U.runGrade hb hx hy hgen hm hk first).requests f).map (Sum.elim d loadDim)
    squares ds ≤ (b+4)*(finrank k B)^2 ∧ ∀ n ∈ ds, n ≤ finrank k Z := by
  dsimp only
  rw [U.grade_trace]
  obtain ⟨hp,hh⟩ := U.trace_price hb hx hy hgen hm (Phases.right f) hk
    (first.run (Phases.left f))
  constructor
  · rw [add_mul]
    simpa only [squares,List.map_append,List.sum_append] using Nat.add_le_add hs hp
  · intro n he
    rcases List.mem_append.mp he with h | h
    · exact (hn n h).trans (B.restrictScalars k).finrank_le
    · exact hh n h

theorem grade_record {F E : Type} [Field F] [Group E] {N : Subgroup E} [N.Normal]
    (z : Grade F N) (hs : (first.requests (Phases.left f)).map d = z.semi)
    (he : z.affine = height k (below B X)) :
    (((U.runGrade hb hx hy hgen hm hk first).requests f).map (Sum.elim d loadDim)).Sublist
      z.budget := by
  rw [U.grade_trace,hs,U.trace_eq, Grade.budget, Grade.line, he]
  split
  · exact List.Sublist.refl _
  · rw [List.append_nil]
    exact List.sublist_append_left _ _

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

