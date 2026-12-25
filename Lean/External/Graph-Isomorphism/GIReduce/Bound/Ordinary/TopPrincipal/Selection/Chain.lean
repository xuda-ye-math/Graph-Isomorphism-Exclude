module

public import GIReduce.Vector.Affine.Principal.Chain
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Collect

@[expose] public section

/-!
# Selection on the final homogeneous frame

Earlier scans ending in a restriction contribute no packing. On returning
through those restrictions the final packing and its trace are unchanged.
-/

namespace GI.Vector.Affine.Frame

variable {p d a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]

theorem build_selection (h : Simple.ExceptionalAut.{0} d a) (R k : ℕ)
    (N : Frame.{0,0} p P d) (hs : N.action.Simple) (hn : 0 < N.dimension)
    (hw : N.action.weight ≤ k) : Nonempty (Selection (build h R k N hs hn hw).result.packed) := by
  induction k generalizing N with
  | zero =>
    exact False.elim ((N.action.weight_pos (N.commutant_field hs hn)).not_ge hw)
  | succ k ih =>
    rw [build]
    dsimp only [Nat.casesAuxOn,Tally.push]
    split
    · rename_i A hA
      have hh := assemble_selection hs hn h R
      rw [hA] at hh
      exact hh
    · rename_i C _
      exact ih C.child C.simple C.positive
        (Nat.le_of_lt_succ ((C.weight_lt C.strict).trans_le hw))

theorem chain_selection (N : Frame.{0,0} p P d) (h : Simple.ExceptionalAut.{0} d a)
    (R : ℕ) (hs : N.action.Simple) (hn : 0 < N.dimension) :
    Nonempty (Selection (N.chain h R hs hn).result.packed) :=
  build_selection h R N.dimension N hs hn (by rw [N.dimension_eq]; exact N.action.weight_le)

end GI.Vector.Affine.Frame
