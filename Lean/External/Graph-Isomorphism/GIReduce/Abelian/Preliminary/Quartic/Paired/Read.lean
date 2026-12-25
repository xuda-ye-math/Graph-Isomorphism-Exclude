module

public import GIReduce.Abelian.Preliminary.Quartic.Paired.Layout

@[expose] public section

/-!
# Reading the two blocks by point lookups

The algebraic inverse of the numbering agrees with two restrictions
of the actual permutation. Both restrictions can be evaluated without
an inverse search in the quotient group.
-/

namespace GI.Abelian.Preliminary.Paired

open GI.Faithful Centers

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    (q : H →* G) (Z : Subgroup G) [Z.Normal]

def blockPoint (left : Bool) (i : Fin n) : Fin (n+n) :=
  finSumFinEquiv (if left then Sum.inl i else Sum.inr i)

def atPoint (left : Bool) (g : Perm (n+n)) (i : Fin n) : Fin n :=
  Sum.elim id id (finSumFinEquiv.symm (g (blockPoint left i)))

theorem atPoint_eq (left : Bool) (x : carrier q Z) (i : Fin n) :
    atPoint left x.val i = (if left then fst q Z x else snd q Z x).val i := by
  cases left <;> simp only [atPoint,blockPoint,Bool.false_eq_true,ite_false,ite_true,
    act_left,act_right,Equiv.symm_apply_apply] <;> rfl

def component (left : Bool) (x : carrier q Z) : Perm n where
  toFun := atPoint left x.val
  invFun := atPoint left (x⁻¹).val
  left_inv i := by
    rw [atPoint_eq,atPoint_eq,map_inv,map_inv]
    cases left <;> simp
  right_inv i := by
    rw [atPoint_eq,atPoint_eq,map_inv,map_inv]
    cases left <;> simp

theorem component_eq (left : Bool) (x : carrier q Z) :
    component q Z left x = (if left then fst q Z x else snd q Z x).val :=
  Equiv.ext (atPoint_eq q Z left x)

def project (left : Bool) (x : carrier q Z) : H :=
  ⟨component q Z left x,(component_eq q Z left x).symm ▸
    (if left then fst q Z x else snd q Z x).property⟩

theorem project_eq (left : Bool) (x : carrier q Z) :
    project q Z left x = if left then fst q Z x else snd q Z x :=
  Subtype.ext (component_eq q Z left x)

def decode (x : carrier q Z) : H × H :=
  (project q Z true x,project q Z false x)

theorem decode_eq (x : carrier q Z) : decode q Z x = read q Z x := by
  rw [decode,project_eq,project_eq]
  rfl

variable {Q : Subgroup (Perm t)} {I : Type} (C : Cover.Chart H Q I n)
    (W : List H) (hw : listGroup W = Z.comap q)

def clipBlocks (b : I → Bool) (x : carrier q Z) :=
  enter q Z C W hw (C.clip b (project q Z true x),C.clip b (project q Z false x))

theorem clipBlocks_eq (b : I → Bool) (x : carrier q Z) :
    clipBlocks q Z C W hw b x = (chart q Z C W hw).clip b x := by
  rw [clipBlocks,project_eq,project_eq]
  rfl

end GI.Abelian.Preliminary.Paired
