module

public import GITheory.Auxiliary.Projection.Closure

@[expose] public section

/-!
# A projection round with two source subspaces

No target subgroup is needed in the state. The two source spaces
decrease independently. They determine the preserving operators
and hence the two algebras used by the next tests.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

structure Stage (P Q : Set (RowEnd F V)) (x : V) where
  U : Submodule F V
  W : Submodule F V
  cross : Cross P Q
  left : Detected P x U
  right : Detected Q x W
  insideU : space (generated Q W) x ≤ U
  insideW : space (generated P U) x ≤ W
  onU : generated Q W ≤ preserve U
  onW : generated P U ≤ preserve W

variable {x y z : V} {p q : (RowEnd F V)ˣ} {a b : RowEnd F V}
  {U W : Submodule F V}
  {P Q : Set (RowEnd F V)}

namespace Stage

def initial (h : Cross P Q) (x : V) : Stage P Q x where
  U := ⊤
  W := ⊤
  cross := h
  left := Detected.top _ _
  right := Detected.top _ _
  insideU := le_top
  insideW := le_top
  onU := fun _ _ _ _ => Submodule.mem_top
  onW := fun _ _ _ _ => Submodule.mem_top

variable (S : Stage P Q x)

def flip : Stage Q P x :=
  ⟨S.W,S.U,S.cross.symm,S.right,S.left,S.insideW,S.insideU,S.onW,S.onU⟩

abbrev D := generated P S.U
abbrev E := generated Q S.W
abbrev newU := space S.E x
abbrev newW := space S.D x

theorem comm : Cross (F := F) (V := V) S.D S.E := S.cross.both S.U S.W

theorem new_left : Detected P x S.newU := (S.cross.right S.W).detect x

theorem new_right : Detected Q x S.newW := S.flip.new_left

theorem descendD : generated P S.newU ≤ S.D :=
  S.left.nested (gen _ _) S.insideU

theorem descendE : generated Q S.newW ≤ S.E :=
  S.flip.descendD

def next : Stage P Q x where
  U := S.newU
  W := S.newW
  cross := S.cross
  left := S.new_left
  right := S.new_right
  insideU := include_space S.descendE x
  insideW := include_space S.descendD x
  onU := S.descendE.trans (internal x)
  onW := S.descendD.trans (internal x)

theorem upper_left : S.newW ≤ S.U := space_subset S.left.base preserves

theorem upper_right : S.newU ≤ S.W := S.flip.upper_left

def Stable : Prop := S.U = S.newU ∧ S.W = S.newW

theorem common (h : S.Stable) :
    S.U = S.W ∧ S.U = space S.D x ∧ S.U = space S.E x := by
  have hl : S.U ≤ S.W := h.1.le.trans S.upper_right
  have hr : S.W ≤ S.U := h.2.le.trans S.upper_left
  exact ⟨le_antisymm hl hr,(le_antisymm hl hr).trans h.2,h.1⟩

def rank := finrank F S.U + finrank F S.W

variable [Module.Finite F V]

theorem cap : S.rank ≤ 2 * finrank F V := by
  rw [rank,two_mul]
  exact Nat.add_le_add (Submodule.finrank_le _) (Submodule.finrank_le _)

theorem decrease (h : ¬ S.Stable) : S.next.rank < S.rank := by
  have hl := Submodule.finrank_mono S.insideU
  have hr := Submodule.finrank_mono S.insideW
  change finrank F S.newU + finrank F S.newW < finrank F S.U + finrank F S.W
  by_cases he : S.U = S.newU
  · have ne : S.W ≠ S.newW := fun e => h ⟨he,e⟩
    exact Nat.add_lt_add_of_le_of_lt hl (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne S.insideW ne.symm))
  · exact Nat.add_lt_add_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne S.insideU (Ne.symm he))) hr

end Stage

end GI.Auxiliary.Projection
