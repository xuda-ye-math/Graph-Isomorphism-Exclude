module

public import GIReduce.LogSquared.Positions.BlockSectionSize

@[expose] public section

/-!
# One section comparison on the stabilizer of the common intersection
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

open GI.FiniteAlgebra.Transport
variable [FiniteDimensional k Z] (h : C ≤ B) (hc : U.Stable C) (hb : U.Stable B)
    (hx : Aligned C B X) (hy : Aligned C B Y) {x : Z} (hgen : X = Submodule.span A {x})
    (l : List G) (hl : listGroup l = ⊤) (hn : 2^l.length ≤ Nat.card G)

abbrev question :=
  (U.lifts h hc hb).task (origin h hx) (origin h hy)

omit [FiniteDimensional k Z] in
theorem question_exact :
    U.question h hc hb hx hy = {g | U.move X g = Y} := by
  rw [question, original h hx hy _ U.act (fun _ _ => rfl)]
  ext g
  change (U.move X g : Set Z) = (Y : Set Z) ↔ U.move X g = Y
  exact SetLike.coe_injective.eq_iff

def branch (hgen : X = Submodule.span A {x}) (hl : listGroup l = ⊤)
    (hn : 2^l.length ≤ Nat.card G) :
    Query (fun _ : Lifts.Call k (project h) => Stack.Reply (U.question h hc hb hx hy))
      (Stack.Reply {g | U.move X g = Y}) :=
  letI := differences_finite k h (B.mkQ x) (generator hx.sum hgen)
  ((U.lifts h hc hb).plan (origin h hx) (origin h hy) l hl hn).bind fun r =>
    .done ⟨r.answer,r.sound.trans (U.question_exact h hc hb hx hy),r.short⟩

variable (next : Lifts.Call k (project h) → Stack.Reply (U.question h hc hb hx hy))

def sizes (hgen : X = Submodule.span A {x}) (hl : listGroup l = ⊤)
    (hn : 2^l.length ≤ Nat.card G) :=
  ((U.branch h hc hb hx hy l hgen hl hn).requests next).map
    (fun _ => finrank k (Differences h × k))

theorem sizes_eq : U.sizes h hc hb hx hy l next hgen hl hn =
    if height k h = 0 then [] else [height k h+1] := by
  let _ := differences_finite k h (B.mkQ x) (generator hx.sum hgen)
  rw [sizes, branch, Query.requests_bind, Query.requests, List.append_nil]
  exact (U.lifts h hc hb).plan_cost _ _ l hl hn next

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

