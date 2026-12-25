module

public import GIReduce.LogSquared.Positions.BlockSectionChild
public import GIReduce.Query.Substitute

@[expose] public section

/-!
# The child service receives the homogeneous action and both vectors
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

open BudgetTest

def send (_q : Lifts.Call k (project h)) :
    Query (Child.Reply (F := k) (H := G) (V := Differences h × k))
      (Stack.Reply (U.question h hc hb hx hy)) :=
  .ask ((U.lifts h hc hb).child (origin h hx) (origin h hy)) fun r =>
    .done ⟨r.answer,r.sound.trans ((U.lifts h hc hb).child_exact _ _),r.short⟩

def issue (hgen : X = Submodule.span A {x}) (hl : listGroup l = ⊤)
    (hn : 2^l.length ≤ Nat.card G) :=
  (U.branch h hc hb hx hy l hgen hl hn).substitute (U.send h hc hb hx hy)

variable (service : ∀ q : Child k G (Differences h × k), q.Reply)

theorem issued :
    ((U.issue h hc hb hx hy l hgen hl hn).requests service).map
      (fun _ => finrank k (Differences h × k)) =
    if height k h = 0 then [] else [height k h+1] := by
  rw [issue, Query.requests_substitute,
    ← U.sizes_eq h hc hb hx hy hgen l hl hn (Query.induced (U.send h hc hb hx hy) service)]
  unfold sizes
  generalize (U.branch h hc hb hx hy l hgen hl hn).requests _ = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.map_append, ih]
    rfl

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

