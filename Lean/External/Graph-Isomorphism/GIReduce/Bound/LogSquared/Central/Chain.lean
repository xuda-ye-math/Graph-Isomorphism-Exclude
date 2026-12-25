module

public import GIReduce.Bound.LogSquared.Central.Collect
public import GIReduce.Bound.LogSquared.Affine.Origin

@[expose] public section

/-!
# Preserving the source on the final induced row

All restriction steps compose before any pair of rows is compared.
The final quotient is an ordinary chain with an additional width
bound. It still acts on the original permutation domain.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

variable [DecidableEq P]

abbrev Compact (N : Frame.{0,0} p P d) (R : ℕ) :=
  {C : N.Chain Chief.tablePower R //
    C.packed.size ≤ C.packed.slots * band d C.last.child.dimension}

def build (main : CFSG) (R : ℕ) (k : ℕ) (N : Frame.{0,0} p P d)
    (hs : N.action.Simple) (hn : 0 < N.dimension) (hw : N.action.weight ≤ k) :
    Tally d (Fintype.card P) (k * N.dimension ^ 2) (Compact N R) := by
  cases k with
  | zero =>
    exact False.elim ((N.action.weight_pos (N.commutant_field hs hn)).not_ge hw)
  | succ k =>
    let b := assemble hs hn main R
    match b.result with
    | .packed A =>
      exact ⟨⟨⟨Restriction.refl N hs hn,A.val⟩,A.property⟩,b.scans,b.rounds,b.steps,b.listed,b.limit,
        b.bound.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),b.length,b.work⟩
    | .restrict C =>
      let y := build main R k C.child C.simple C.positive
        (Nat.le_of_lt_succ ((C.weight_lt C.strict).trans_le hw))
      exact b.push y (fun z => ⟨⟨C.comp z.val.last,z.val.packed⟩,z.property⟩) (by
        rw [Nat.succ_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left C.smaller _)) _)

def chain (N : Frame.{0,0} p P d) (main : CFSG)
    (R : ℕ) (hs : N.action.Simple) (hn : 0 < N.dimension) :
    Tally d (Fintype.card P) (N.dimension * N.dimension ^ 2) (Compact N R) :=
  build main R N.dimension N hs hn (by rw [N.dimension_eq]; exact N.action.weight_le)


variable (C : N.Restriction)

omit [DecidableEq P] in
theorem source {s : ℕ} (u : Chief.FromCover N s) : Chief.FromCover C.child s := by
  obtain ⟨n,hn,H,⟨O⟩⟩ := u
  exact ⟨n,hn,H,⟨O.pull _ C.embed C.project C.onto C.equivariant⟩⟩

omit [DecidableEq P] in
theorem envelope {s : ℕ} (h : N.Envelope k s) : C.child.Envelope k s := by
  refine ⟨h.large,h.characteristic,(Nat.card_le_card_of_surjective C.project C.onto).trans h.card,
    h.degree,C.narrow.trans h.width,by rw [C.points]; exact h.points,?_⟩
  apply C.short.trans
  exact max_le h.gens ((Nat.pow_le_pow_left h.degree 2).trans_eq (pow_mul _ 6 2).symm)

end GI.LogSquared.Central
