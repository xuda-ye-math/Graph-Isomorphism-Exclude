module

public import GITheory.LogSquared.Classical.SpDouble

@[expose] public section

/-!
# Parameters and a nonscalar test on two hyperbolic planes
-/

namespace GI.LogSquared.Classical.Twist.Data.Symplectic
open CFSG.Open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

open Multiplicative

def pairCenter : Multiplicative (F × F × F) →* StatedSp (n+2) F where
  toFun t := pairRow 0 0 t.toAdd.1 t.toAdd.2.1 t.toAdd.2.2
  map_one' := pairRow_zero
  map_mul' a b := by rw [pairRow_mul]; simp

def pairEmbed : StatedSp n F →* StatedSp (n+2) F := embed.comp embed

def pairParameters [CharP F 2] :
    Parameters (pairEmbed (n := n) (F := F)) (Col n F × Col n F) (F × F × F) where
  center := pairCenter
  row z := pairRow z.1 z.2 0 0 0
  c := (form n F).evenForm
  test := ofAdd (0,0,1)
  shift := doubleShift shift
  commute z t := by
    simp [pairCenter,pairRow_mul]
  multiply z w := by
    simp [pairCenter,pairRow_mul,Alternating.evenForm]
  central l t := by
    simp [pairCenter,pairEmbed,pairRow_block]
  transport l u := pairRow_block l _ _ _ _ _
  hit := (form n F).even_hit

theorem second_move :
    (act (pairRow (0 : Col n F) 0 0 0 1) (coords.symm (finish (n+1) F))) =
      coords.symm (0,headVec 1 0,1) := by
  apply coords.injective
  rw [LinearEquiv.apply_symm_apply]
  change motion (pairRow _ _ _ _ _) (finish (n+1) F) = _
  rw [pairRow,map_mul,Equiv.Perm.mul_apply,rows.block,rows.row]
  simp [Alternating.shear,finish]

theorem pair_test_image [CharP F 2] :
    QuotientGroup.mk' ((StatedScalars _ F).subgroupOf (StatedSp (n+2) F))
      (pairParameters.center (pairParameters (n := n) (F := F)).test) ≠ 1 := by
  apply nonscalar_image
  rintro ⟨a,ha⟩
  have h := ha (coords.symm (finish (n+1) F))
  change act (pairRow (0 : Col n F) 0 0 0 1) _ = _ at h
  rw [second_move,← map_smul] at h
  have he := congrArg (fun z : Plane (n+1) F => (coords z.2.1).1) (coords.symm.injective h)
  simp [headVec,finish] at he

end
end GI.LogSquared.Classical.Twist.Data.Symplectic
