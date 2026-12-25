module

public import GITheory.LogSquared.Classical.SpOdd
public import GITheory.LogSquared.Classical.SpStabilizer
public import GITheory.LogSquared.Classical.PairInclusion

@[expose] public section

/-!
# Two successive symplectic rows and their central correction
-/

namespace GI.LogSquared.Classical.Twist.Data.Symplectic
open CFSG.Open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

def headVec (a : F) (x : Col n F) : Col (n+1) F := coords.symm (a,x,0)

theorem head_add (a b : F) (x y : Col n F) :
    headVec a x + headVec b y = headVec (a+b) (x+y) := by
  unfold headVec
  rw [← map_add]
  simp

theorem head_pair (a b : F) (x y : Col n F) :
    (form (n+1) F).value (headVec a x) (headVec b y) = (form n F).value x y := by
  change bracket _ _ = _
  rw [← coords_form]
  simp [headVec,Alternating.plane]

theorem head_act (x y : Col n F) (a t : F) :
    shift (row x t) (headVec a y) = headVec (a+(form n F).value x y) y := by
  apply coords.injective
  change planeAct (row x t) (a,y,0) = _
  have he : planeAct (row x t) (a,y,0) = (form n F).shear x t (a,y,0) := rows.row _ _ _
  rw [he]
  simp [headVec,Alternating.shear]

theorem head_block (l : StatedSp n F) (a : F) (x : Col n F) :
    shift (embed l) (headVec a x) = headVec a (shift l x) := by
  apply coords.injective
  change planeAct (embed l) (a,x,0) = _
  rw [planeAct_embed,headVec,LinearEquiv.apply_symm_apply]
  rfl

def pairRow (x y : Col n F) (a b c : F) : StatedSp (n+2) F :=
  row (headVec c x) a * embed (row y b)

theorem pairRow_mul (x y u v : Col n F) (a b c d e f : F) :
    pairRow x y a b c * pairRow u v d e f =
      pairRow (x+u) (y+v) (a+d+(form n F).value x u) (b+e+(form n F).value y v)
        (c+f+(form n F).value y u) := by
  unfold pairRow
  rw [← mul_assoc,mul_assoc (row _ _),rows.block_mul,head_act,
    ← mul_assoc,rows.mul,head_pair,head_add,mul_assoc,← map_mul,rows.mul,add_assoc c]

theorem pairRow_block (l : StatedSp n F) (x y : Col n F) (a b c : F) :
    embed (embed l) * pairRow x y a b c =
      pairRow (shift l x) (shift l y) a b c * embed (embed l) := by
  unfold pairRow
  rw [← mul_assoc,rows.block_mul,head_block,mul_assoc,← map_mul,rows.block_mul,
    map_mul,mul_assoc]

theorem pairRow_zero : pairRow (0 : Col n F) 0 0 0 0 = 1 := by
  have he (k : ℕ) : row (0 : Col k F) 0 = 1 := by
    apply motion_injective
    rw [map_one]
    ext1 x
    rw [rows.row,Alternating.shear_zero]
    rfl
  have hv : headVec (0 : F) (0 : Col n F) = 0 :=
    map_zero (coords (n := n) (F := F)).symm
  rw [pairRow,hv,he,he,map_one,mul_one]

end
end GI.LogSquared.Classical.Twist.Data.Symplectic
