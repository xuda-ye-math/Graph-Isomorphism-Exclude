module

public import GIReduce.Bound.LogSquared.Central.Advance

@[expose] public section

/-!
# Packing short quotients through centralizer descent

Widths add when the layer and the remaining centralizer are combined.
The slot charges still multiply in the underlying algebra.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

abbrev Pack (K : N.NormalNode) (a r : ℕ) :=
  {B : N.Packing K a r // B.size ≤ B.slots * band d N.dimension}

inductive Exit (N : Frame.{0,0} p P d) (K : N.NormalNode) (r : ℕ)
  | packed (B : Pack K Chief.tablePower r)
  | restrict (C : N.StrictRestriction)

variable [DecidableEq P] (hs : N.action.Simple) (hn : 0 < N.dimension)

def collect (main : CFSG) (R : ℕ) (hs : N.action.Simple)
    (hn : 0 < N.dimension) (k : ℕ) (K : N.NormalNode) (hk : N.action.slotDegree K.group ≤ k) :
    Tally d (Fintype.card P) k (Exit N K R) := by
  have he := N.commutant_field hs hn
  have := N.dimension_pos_iff.mp hn
  cases k with
  | zero => exact False.elim ((N.action.slotDegree_pos he _).not_ge hk)
  | succ k =>
    let b := findLayer K hs hn
    let next (A : Step K Chief.tablePower R) : Tally d (Fintype.card P) (k+1) (Exit N K R) :=
      let t := collect main R hs hn k A.val.next (Nat.le_of_lt_succ ((A.val.strict he hs).trans_le hk))
      t.append b A.val (fun
        | .packed B => .packed ⟨Packing.prepend he hs A.val B.val,by
          change A.val.quotient.size+B.val.size ≤ (A.val.slots+B.val.slots)*_
          rw [add_mul]; exact Nat.add_le_add A.property B.property⟩
        | .restrict r => .restrict r)
    match b.answer with
    | .scalar hc => exact Tally.single b (.packed ⟨Packing.finish he hc,Nat.zero_le _⟩)
    | .restrict r => exact Tally.single b (.restrict r)
    | .abelian u => exact next (commutative he u)
    | .perfect u => exact next (semisimple he hs u main)


def assemble (main : CFSG) (R : ℕ) :
    Tally d (Fintype.card P) (N.dimension ^ 2) (Exit N N.initial R) :=
  collect main R hs hn _ N.initial (by rw [N.dimension_eq]; exact N.action.slotDegree_le _)

end GI.LogSquared.Central
