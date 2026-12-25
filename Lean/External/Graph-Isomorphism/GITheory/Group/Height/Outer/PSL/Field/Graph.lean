module

public import GITheory.Group.Height.Outer.PSL.Field.Diagonal
public import GITheory.Group.Height.Outer.PSL.Normalizer.Graph

@[expose] public section

/-!
# Inverse transpose on the coordinate stabilizer

Conjugation by inverse transpose reverses every root. It exchanges
the diagonal scalars but leaves the common field automorphism fixed.
-/

noncomputable section

namespace GI.Height.OuterBudget.Projective

open scoped MatrixGroups

variable {n : ℕ} {F : Type*} [Field F] [Finite F] {i j : Fin (n+3)}

theorem graph_on_root (e : stabilizer n F) (hij : i ≠ j) (a : F) :
    (graph * e.val * graph : MulAut PSL(n+3,F)) (root hij a) = root hij (coord e hij.symm a) := by
  rw [MulAut.mul_apply,MulAut.mul_apply,graph_root,on_root,map_neg,graph_root,neg_neg]

def reverseRoots (e : stabilizer n F) : stabilizer n F :=
  ⟨graph * e.val * graph,fun _ _ hij a => ⟨_,graph_on_root e hij a⟩⟩

theorem graph_swap (e : stabilizer n F) :
    graph * e.val = (reverseRoots e).val * graph := by
  dsimp only [reverseRoots]
  rw [mul_assoc,graph_sq,mul_one]

theorem coord_reverse (e : stabilizer n F) (hij : i ≠ j) (a : F) :
    coord (reverseRoots e) hij a = coord e hij.symm a := by
  apply root_injective hij
  rw [← on_root]
  exact graph_on_root e hij a

theorem field_reverse (e : stabilizer n F) :
    fieldMap n F (reverseRoots e) = fieldMap n F e := by
  ext a
  let h := Fin.succ_ne_zero (0 : Fin (n+2))
  change ratio (reverseRoots e) h a = ratio e h a
  rw [ratio,coord_reverse,coord_reverse]
  exact ratio_unique e h.symm h a

end GI.Height.OuterBudget.Projective
