module

public import GIReduce.LogSquared.Coordinates.RowResult

@[expose] public section

/-! # Separate the lifted projective answer from its scalar correction -/

set_option autoImplicit false
namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

variable [Fintype (Whole C c main O)] (s : List R.group) (hs : listGroup s = R.limit c main O)

variable (D : R.atlas c main O s hs)

variable {F : Type} [Field F] [Module F V]
    (M : LineModel (R.tableAt c main O s hs) F V)
    (ρ : LinearRight F R.group V)
    (factor : ∀ g : R.here c main O, ∃ a : Fˣ, ∀ y,
      M.model.act (R.φ c main O s hs g) y = (a : F) • ρ.act g.val y)
    {n k b : ℕ} (e : Basis (Fin n) F V) [DecidableEq F] [Finite F] [Algebra (ZMod p) F]
    (B : Basis (Fin k) (ZMod p) F) (v z : V)

def lineResult
    (ans : Dispatch.Result (R.request c main O s hs D M e v z).solutions 0 b) :
    Dispatch.Result (LineCorrection.lines (ρ.comap (R.here c main O).subtype) v z) 0 b :=
  D.line M (R.linear c main O _) e v z
    (R.originalPerm c main O) (R.original_faithful c main O)
    (R.φ c main O s hs) (R.inside c main O s hs) (R.inside_top c main O s hs)
    (ρ.comap (R.here c main O).subtype) factor ans

theorem exactBranch_answer
    (ans : Dispatch.Result (R.request c main O s hs D M e v z).solutions 0 b) :
    (R.exactBranch c main O s hs D M ρ factor e B v z ans).answer =
      (LineCorrection.recover (ρ.comap (R.here c main O).subtype) e
        ((N.domain.restrict R.group).restrict (R.limit c main O)) B v z
        (R.lineResult c main O s hs D M ρ factor e v z ans)).answer := rfl

end Row
end Native
end
end GI.LogSquared.Coordinates
