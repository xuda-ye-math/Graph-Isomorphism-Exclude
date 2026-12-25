module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Layout
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Call

@[expose] public section

/-!
# Descent of the actual mixed outer action

The moving positions record the original slot motion. On every
retained atom the outer permutation is literally the permutation
on the recognized letters. Both actions factor through the original
linear image, also when the cover itself is outside the class bound.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

def CoordinateOuter {b : ℕ} {S : Coordinate.Chart N} {i : Fin S.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V] {A : S.Action i F V}
    (D : Coordinate.WideLabel A b) : D.K →* Perm D.X :=
  D.layout.outer D.formal.map

namespace AtomRow

set_option maxHeartbeats 800000

variable (z : C.AtomRow)

abbrev factors := z.split.factors z.labels z.J z.q z.hJ

def bigFix (g : z.subgroup) (j : z.Big) : C.slotFix j.val :=
  ⟨g.val.val,(SlotOrbit.mem_fix _ _ _).mpr (z.split.fixed z.labels z.J z.q g j)⟩

theorem letter_value (g : z.subgroup) (j : z.Big) (c : Large (z.labels j))
    (x : Atom (z.labels j) c.val) :
    ((z.factors g j c).val x).val =
      C.letterPerm j.val z.main (z.compressed j) (z.bigFix g j) x.val := rfl

def outer : z.subgroup →* Perm (z.Small ⊕ (Σ b, LetterType z.labels b)) :=
  CoordinateOuter z.wide

theorem outer_small (g : z.subgroup) (i : z.Small) :
    z.outer g (.inl i) = .inl (z.split.moving g.val i) := rfl

theorem outer_large (g : z.subgroup) (b : Key z.labels) (x : LetterType z.labels b) :
    z.outer g (.inr ⟨b,x⟩) =
      .inr ⟨b,(z.factors g b.1 b.2).val x⟩ := rfl

theorem outer_respects (g : z.subgroup) (hg : g.val.val ∈ N.action.left.ker) :
    z.outer g = 1 := by
  apply Perm.ext
  intro i
  rcases i with i | ⟨⟨j,c⟩,x⟩
  · exact (z.outer_small g i).trans (congrArg Sum.inl (Subtype.ext
      (DFunLike.congr_fun (MonoidHom.mem_ker.mp (C.invisible_perm hg)) i.val)))
  have h : (z.factors g j c).val x = x := by
    apply Subtype.ext
    rw [z.letter_value]
    rw [(C.letterPerm_eq_one _ _ _ _).mpr (C.movingAut_invisible _ (z.bigFix g j) hg)]
    rfl
  exact (z.outer_large g ⟨j,c⟩ x).trans (congrArg Sum.inr (congrArg (@Sigma.mk (Key z.labels) (LetterType z.labels) ⟨j,c⟩) h))

theorem respects : z.wide.Respects := z.outer_respects

end AtomRow
end GI.Vector.Affine.Frame.Chief

end
