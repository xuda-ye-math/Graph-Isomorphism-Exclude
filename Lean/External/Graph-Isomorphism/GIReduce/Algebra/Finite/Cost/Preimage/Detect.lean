module

public import GIReduce.Algebra.Finite.Cost.Preimage.Full
public import GIReduce.Algebra.Finite.Cost.Preimage.Complete
public import GIReduce.Algebra.Finite.Cost.Permutation.Monotone

@[expose] public section

/-!
# Deciding the terminal affine branch

Compute the derived subgroup once and scan its generators for a
nonzero displacement. In the principal case test the character on
the original generators. Character images are supplied as matrices.
-/

namespace GI.FiniteAlgebra

namespace AdditiveProgram

variable {G V X : Type*} {e p : ℕ}

def allZero : List G → Plan G V e p Bool
  | [] => .done true
  | g::s => (read g).bind fun x => (zero x).bind fun z => if z then allZero s else .done false

abbrev Detect (G X V : Type*) (e p : ℕ) :=
  Duplex.Reply (PermutationProgram.Reply (G := G) (X := X)) (Reply (G := G) (V := V) (e := e) p)

def detect [One G] [Fintype X] (xs : List X) (s : List G) :
    Query (Detect G X V e p) (List G × Bool) :=
  (Duplex.left (PermutationProgram.derived xs s 1)).bind fun ds =>
  (Duplex.right (allZero ds)).bind fun z => .done (ds,z)

def detectUnits (d b m : ℕ) := PermutationProgram.derivedUnits d b m 1 + (d*d)*2

variable [Group G] [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]
    (a : Coordinates (ZMod p) V) (f : G → V)

theorem allZero_spec (s : List G) :
    let _ := a.decEq
    Duplex.Uses (service a f) (allZero s) (s.all fun g => decide (f g = 0)) (s.length*2) := by
  intro inst
  induction s with
  | nil => exact Duplex.Uses.ret _ _ _
  | cons g s ih =>
    rw [allZero,List.all_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [show 2 = (1+1 : ℕ) from rfl, Nat.add_assoc]
    refine (read_spec a f _).bind ?_
    have h : Duplex.Uses (service a f) (zero (f g)) (decide (f g = 0)) 1 := ⟨rfl,le_rfl⟩
    refine h.bind ?_
    cases decide (f g = 0)
    · exact Duplex.Uses.ret _ _ _
    · exact ih

variable [DecidableEq G] [Fintype X] [DecidableEq X] (π : RightAction G X)

def detectService := Duplex.service (PermutationProgram.service π) (service a f)

theorem detect_spec (hπ : Function.Injective π.toPerm) (xs : List X) (hx : ∀ x, x ∈ xs)
    (s : List G) {b m : ℕ} (hb : xs.length ≤ b) (hm : s.length ≤ m) :
    let _ := a.decEq
    let ds := NormalList.derived π xs s 1
    Duplex.Uses (detectService a f π) (detect xs s) (ds,ds.all fun g => decide (f g = 0))
      (detectUnits (Fintype.card X) b m) := by
  unfold detectService detect detectUnits
  refine ((PermutationProgram.derived_spec π hπ xs hx hb s hm 1).uses.left _).bind ?_
  have hl := NormalList.derived_length π xs s hπ hx 1
  rw [Nat.card_eq_fintype_card] at hl
  exact ((((allZero_spec a f _).relax (Nat.mul_le_mul_right 2 hl)).right
    (PermutationProgram.service π))).thenRet (NormalList.derived π xs s 1,·)

end AdditiveProgram

namespace ScalarProgram

variable {G H : Type*} [One H] (χ : G → H)

def nontrivial : List G → Plan G H (Option G)
  | [] => .done none
  | g::s => (equal (χ g) 1).bind fun e => if e then nontrivial s else .done (some g)

theorem nontrivial_spec {G H : Type*} [Group G] [Group H] [DecidableEq H]
    (χ : G → H) (s : List G) :
    Computes (nontrivial χ s) (s.find? fun g => decide (χ g ≠ 1)) s.length := by
  induction s with
  | nil => exact Computes.done _
  | cons g s ih =>
    rw [nontrivial,List.find?_cons,List.length_cons,Nat.add_comm]
    refine (Computes.equal _ _).bind ?_
    by_cases he : χ g = 1
    · simpa only [he,decide_true,ite_true,ne_eq,not_true_eq_false,decide_false] using ih
    · simpa only [he,decide_false,ne_eq,not_false_eq_true,decide_true,Bool.false_eq_true,ite_false]
        using (Computes.done (G := G) (H := H) (some g)).relax (Nat.zero_le s.length)

end ScalarProgram
end GI.FiniteAlgebra
