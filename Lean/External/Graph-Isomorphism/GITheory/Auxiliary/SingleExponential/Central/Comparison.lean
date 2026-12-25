module

public import GITheory.Auxiliary.Residue.Rule
public import GITheory.Auxiliary.Projection.Action

@[expose] public section

/-!
# Adjoining a comparison of two arrows

A unit on P × U must preserve the two summands by the projection
equation. Two further fixed coordinates carry the identity and the
arrow from P into U. The comparison therefore extracts the original
unit on P by reading one diagonal block.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Comparison

open GI.Auxiliary.Residue GI.Auxiliary.Projection GI.FiniteAlgebra
open GI.Position.Batches Module MulOpposite

variable {F G D P U S : Type} [Field F] [Group G]
    [AddCommGroup D] [Module F D] [AddCommGroup P] [Module F P]
    [AddCommGroup U] [Module F U] [AddCommGroup S] [Module F S]

abbrev Test (F D : Type) := D × F × F × F

def Valid (R : Rule F G D (RowEnd F U) (RowEnd F U)) (g : G) (Y : (RowEnd F U)ˣ) : Prop :=
  ∀ d, R.left d * Y.val = Y.val * R.right (R.action.act g d)

def column (B : D →ₗ[F] RowEnd F U) (L : P →ₗ[F] U) (d : Test F D) : End F (P × U) where
  toFun z := ((d.2.1 + d.2.2.1) • z.1, (B d.1).unop z.2 + d.2.1 • z.2 + d.2.2.2 • L z.1)
  map_add' := by
    intro x y
    simp [smul_add,add_assoc,add_left_comm,add_comm]
  map_smul' := by
    intro c x
    simp [smul_add,smul_smul,mul_comm]

theorem apply_column (B : D →ₗ[F] RowEnd F U) (L : P →ₗ[F] U) (d : Test F D) (z : P × U) :
    column B L d z =
      ((d.2.1 + d.2.2.1) • z.1, (B d.1).unop z.2 + d.2.1 • z.2 + d.2.2.2 • L z.1) := rfl

def operator (B : D →ₗ[F] RowEnd F U) (L : P →ₗ[F] U) :
    Test F D →ₗ[F] RowEnd F (P × U) where
  toFun d := op (column B L d)
  map_add' d e := by
    apply row_ext
    intro z
    change column B L (d+e) z = column B L d z + column B L e z
    simp [apply_column,add_smul,add_assoc,add_left_comm,add_comm]
  map_smul' c d := by
    apply row_ext
    intro z
    change column B L (c • d) z = c • column B L d z
    simp [apply_column,smul_add,smul_smul,mul_add]

theorem apply_operator (B : D →ₗ[F] RowEnd F U) (L : P →ₗ[F] U) (d : Test F D) (z : P × U) :
    (operator B L d).unop z =
      ((d.2.1 + d.2.2.1) • z.1, (B d.1).unop z.2 + d.2.1 • z.2 + d.2.2.2 • L z.1) := rfl

variable (R : Rule F G D (RowEnd F U) (RowEnd F U))
    (N N' : P →ₗ[F] S) (ι : S →ₗ[F] U)

def extend : Rule F G (Test F D) (RowEnd F (P × U)) (RowEnd F (P × U)) where
  action := {
    act g := (R.action.act g).prodMap LinearMap.id
    act_one d := Prod.ext (R.action.act_one d.1) rfl
    act_mul g h d := Prod.ext (R.action.act_mul g h d.1) rfl }
  left := operator R.left (ι.comp N)
  right := operator R.right (ι.comp N')

theorem move (g : G) (d : Test F D) :
    (extend R N N' ι).action.act g d = (R.action.act g d.1,d.2) := rfl

theorem unital : (extend R N N' ι).Unital := by
  refine ⟨(0,1,0,0),?_,?_,?_⟩
  · apply row_ext
    intro z
    simp [extend,apply_operator]
  · apply row_ext
    intro z
    simp [extend,apply_operator]
  · intro g
    rw [move]
    simp

def join (X : (RowEnd F P)ˣ) (Y : (RowEnd F U)ˣ) : (RowEnd F (P × U))ˣ :=
  rowUnit ((asEquiv X).prodCongr (asEquiv Y))

theorem apply_join (X : (RowEnd F P)ˣ) (Y : (RowEnd F U)ˣ) (z : P × U) :
    (join X Y).val.unop z = (X.val.unop z.1,Y.val.unop z.2) := rfl

theorem joined (g : G) (X : (RowEnd F P)ˣ) (Y : (RowEnd F U)ˣ) :
    Valid (extend R N N' ι) g (join X Y) ↔
      Valid R g Y ∧ ∀ p, Y.val.unop (ι (N p)) = ι (N' (X.val.unop p)) := by
  constructor
  · intro h
    have he (d : Test F D) (z : P × U) := LinearMap.congr_fun (congrArg unop (h d)) z
    constructor
    · intro d
      apply row_ext
      intro y
      simpa [row_mul,apply_join,move,extend,apply_operator] using
        congrArg Prod.snd (he (d,0,0,0) (0,y))
    intro p
    simpa [row_mul,apply_join,move,extend,apply_operator] using
      congrArg Prod.snd (he (0,0,0,1) (p,0))
  rintro ⟨h,hp⟩ d
  apply row_ext
  intro z
  have hy := LinearMap.congr_fun (congrArg unop (h d.1)) z.2
  rw [row_mul,row_mul] at hy
  rw [row_mul,row_mul,apply_join,apply_join,move]
  simp [extend,apply_operator,hy,hp]

def first (Z : (RowEnd F (P × U))ˣ) : End F P :=
  (LinearMap.fst F P U).comp (Z.val.unop.comp (LinearMap.inl F P U))

def second (Z : (RowEnd F (P × U))ˣ) : End F U :=
  (LinearMap.snd F P U).comp (Z.val.unop.comp (LinearMap.inr F P U))

variable {R N N' ι} {g : G} {Z : (RowEnd F (P × U))ˣ}

theorem blocks (h : Valid (extend R N N' ι) g Z) :
    Z.val.unop = (first Z).prodMap (second Z) := by
  have he (p : P) (u : U) : Z.val.unop (p,0) = ((Z.val.unop (p,u)).1,0) := by
    have hx := LinearMap.congr_fun (congrArg unop (h (0,0,1,0))) (p,u)
    simpa [row_mul,extend,apply_operator] using hx
  apply LinearMap.ext
  rintro ⟨p,u⟩
  refine Prod.ext (congrArg Prod.fst (he p u)).symm ?_
  have ha := congrArg Prod.snd (map_add Z.val.unop (p,0) (0,u))
  rw [he p 0] at ha
  simpa [second] using ha

theorem factor (h : Valid (extend R N N' ι) g Z) :
    ∃ X Y, Z = join X Y ∧ Valid R g Y ∧ ∀ p,
      Y.val.unop (ι (N p)) = ι (N' (X.val.unop p)) := by
  have hb : Function.Bijective Z.val.unop := (asEquiv Z).bijective
  rw [blocks h] at hb
  have hh := Prod.map_bijective.mp
    (show Function.Bijective (Prod.map (first Z) (second Z)) from hb)
  let X := rowUnit (LinearEquiv.ofBijective (first Z) hh.1)
  let Y := rowUnit (LinearEquiv.ofBijective (second Z) hh.2)
  have hz : Z = join X Y := Units.ext (unop_injective (blocks h))
  exact ⟨X,Y,hz,(joined R N N' ι g X Y).mp (hz ▸ h)⟩

theorem exists_iff :
    (∃ Z, Valid (extend R N N' ι) g Z) ↔
      ∃ (X : (RowEnd F P)ˣ) (Y : (RowEnd F U)ˣ), Valid R g Y ∧
        ∀ p, Y.val.unop (ι (N p)) = ι (N' (X.val.unop p)) := by
  constructor
  · rintro ⟨Z,h⟩
    obtain ⟨X,Y,_,ht⟩ := factor h
    exact ⟨X,Y,ht⟩
  rintro ⟨X,Y,h⟩
  exact ⟨_,(joined R N N' ι g X Y).mpr h⟩

end GI.Auxiliary.SingleExponential.Central.Comparison
