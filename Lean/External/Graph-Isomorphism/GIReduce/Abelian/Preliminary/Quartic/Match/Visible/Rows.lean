module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Rank

@[expose] public section

/-!
# Assembling the row permutations

The group acts on the common cover of all the boards and on the row
indices. We retain the destination index as an explicit argument of
each transport. This separates composition of the row permutations
from the dependent types of their marks.
-/

namespace GI.Abelian.Heavy.Compute.Central.Board

variable {B X H I : Type} [Group B] [Group H] [Fintype X]
    {F : I → Board B X} {w : ℕ}

structure RowAction (F : I → Board B X) (H : Type) [Group H] where
  act : H →* MulAut B
  rows : H →* Equiv.Perm I
  denom : ∀ (g : H) (i j : I), rows g i = j → ∀ x : B,
    act g x ∈ (F j).A ↔ x ∈ (F i).A
  source : ∀ (g : H) (i j : I), rows g i = j → ∀ x : B,
    act g x ∈ (F j).W ↔ x ∈ (F i).W

namespace RowAction

variable (R : RowAction F H)

def pass (g : H) (i j : I) (h : R.rows g i = j) : Pass (F i) (F j) where
  map := {
    toFun x := ⟨R.act g x.val,(R.source g i j h _).mpr x.property⟩
    invFun y := ⟨(R.act g).symm y.val,(R.source g i j h _).mp
      (by rw [MulEquiv.apply_symm_apply]; exact y.property)⟩
    left_inv _ := Subtype.ext ((R.act g).symm_apply_apply _)
    right_inv _ := Subtype.ext ((R.act g).apply_symm_apply _)
    map_mul' _ _ := Subtype.ext (map_mul _ _ _) }
  respects x := R.denom g i j h x.val

variable [DecidableEq B] [DecidableEq X] (hw : ∀ i, (F i).points.length ≤ w)

def translate (g : H) (z : I × Fin w) : I × Fin w :=
  (R.rows g z.1,(R.pass g z.1 _ rfl).stretch (hw _) z.2)

theorem translate_apply (g : H) (i j : I) (h : R.rows g i = j) (a : Fin w) :
    R.translate hw g (i,a) = (j,(R.pass g i j h).stretch (hw j) a) := by
  subst j
  rfl

theorem translate_mul (g t : H) (z : I × Fin w) :
    R.translate hw (g*t) z = R.translate hw g (R.translate hw t z) := by
  obtain ⟨i,a⟩ := z
  let j := R.rows t i
  let k := R.rows g j
  have he : R.rows (g*t) i = k := by rw [map_mul]; rfl
  rw [R.translate_apply hw (g*t) i k he, R.translate_apply hw t i j rfl,
    R.translate_apply hw g j k rfl]
  refine congrArg (Prod.mk k)
    ((R.pass t i j rfl).stretch_comp (R.pass g j k rfl) (R.pass (g*t) i k he) ?_ _ _ _)
  intro x
  apply Subtype.ext
  change R.act (g*t) x.val = R.act g (R.act t x.val)
  rw [map_mul,MulAut.mul_apply]

theorem translate_inner (g : H) (i : I) (hi : R.rows g i = i) (x : B)
    (hx : R.act g = MulAut.conj x) :
    (∀ a : Fin w, R.translate hw g (i,a) = (i,a)) ↔ (F i).marked x = 1 := by
  have h : ∀ y, (R.pass g i i hi).map y = MulAut.conjNormal x y := by
    intro y
    apply Subtype.ext
    change R.act g y.val = MulAut.conj x y.val
    rw [hx]
  rw [← Pass.stretch_inner _ _ h (hw i)]
  exact forall_congr' fun a => by rw [R.translate_apply hw g i i hi,Prod.mk.injEq,and_iff_right rfl]

theorem translate_one (z : I × Fin w) : R.translate hw 1 z = z := by
  obtain ⟨i,a⟩ := z
  exact (R.translate_inner hw 1 i (by rw [map_one,Equiv.Perm.one_apply]) 1
    (by rw [map_one,map_one])).mpr (map_one _) a

def marks : H →* Equiv.Perm (I × Fin w) :=
  MonoidHom.mk' (fun g => {
    toFun := R.translate hw g
    invFun := R.translate hw g⁻¹
    left_inv z := by rw [← R.translate_mul,inv_mul_cancel,R.translate_one]
    right_inv z := by rw [← R.translate_mul,mul_inv_cancel,R.translate_one]
  }) (fun g h => Equiv.ext (R.translate_mul hw g h))

end RowAction
end GI.Abelian.Heavy.Compute.Central.Board

