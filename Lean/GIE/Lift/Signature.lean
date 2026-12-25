module

public import GIE.Lift.Stamp

@[expose] public section

/-! # A common palette fixed on the first scene -/

noncomputable section
namespace GIE.Lift

open GI GI.FiniteAlgebra.Transport Equiv
open GIE.Transport GIE.Occurrences GIE.Records GIE.Records.Weighted

variable {n m k t : ℕ}
open GIE.Closure

namespace Scene

def width (n : ℕ) := (n+1)*(n*n)
abbrev Palette (n : ℕ) := Fin n → Fin n → Bits

def test (D L : Palette n) (P : Relation (Fin n)) (x : Fin n) (j : Fin (width n)) (y : Fin n) :=
  (j.divNat.val = 0 ∧ P x y) ∨
  (0 < j.divNat.val ∧ ¬ mass P L x y (D j.modNat.divNat j.modNat.modNat) < j.divNat.val)

def signature (D L : Palette n) (P : Relation (Fin n)) (x : Fin n) : Label (width n*n) :=
  (stamp (test D L P x),[])

variable {P Q : Relation (Fin n)} {D L : Palette n} {x y : Fin n}

theorem test_at (r : Fin (n+1)) (a b v : Fin n) :
    test D L P x (finProdFinEquiv (r,finProdFinEquiv (a,b))) v ↔
      (r.val = 0 ∧ P x v) ∨ (0 < r.val ∧ ¬ mass P L x v (D a b) < r.val) := by
  have h (r : Fin (n+1)) (s : Fin (n*n)) :
      test D L P x (finProdFinEquiv (r,s)) v ↔
      (r.val = 0 ∧ P x v) ∨ (0 < r.val ∧ ¬ mass P L x v (D s.divNat s.modNat) < r.val) :=
    iff_of_eq (congrArg (fun z : Fin (n+1) × Fin (n*n) =>
      (z.1.val = 0 ∧ P x v) ∨
      (0 < z.1.val ∧ ¬ mass P L x v (D z.2.divNat z.2.modNat) < z.1.val))
      (finProdFinEquiv.symm_apply_apply (r,s)))
  rw [h]
  exact iff_of_eq (congrArg (fun z : Fin n × Fin n =>
    (r.val = 0 ∧ P x v) ∨ (0 < r.val ∧ ¬ mass P L x v (D z.1 z.2) < r.val))
    (finProdFinEquiv.symm_apply_apply (a,b)))

theorem amount_le (p : Fin n → Prop) : amount p ≤ n := by
  simpa [amount] using (Nat.card_le_card_of_injective (Subtype.val : {i // p i} → Fin n)
    Subtype.val_injective)

theorem read_test (hp : Equivalence P)
    (e : signature L L P x = signature L L P y) : refine L P x y := by
  have z (r : Fin (n+1)) (a b v : Fin n) :=
    cell_equal (P := test L L P x) (Q := test L L P y)
      (congrArg Prod.fst e) (finProdFinEquiv (r,finProdFinEquiv (a,b))) v
  simp only [test_at] at z
  constructor
  · simpa using (z 0 x y y).mpr (by simp [hp.refl])
  apply (histogram hp x y).mpr
  intro a b
  let u := mass P L x b (L a b)
  let v := mass P L y b (L a b)
  have h (r : ℕ) (hr : r ≤ n) (h : 0 < r) : (¬ u < r) ↔ (¬ v < r) := by
    simpa [u,v,h,h.ne'] using z ⟨r,Nat.lt_succ_of_le hr⟩ a b b
  have hu : u ≤ n := amount_le _
  have hv : v ≤ n := amount_le _
  change u = v
  rcases lt_trichotomy u v with hv'|he|hu'
  · exact False.elim (((h v hv (by omega)).mpr (lt_irrefl _)) hv')
  · exact he
  · exact False.elim (((h u hu (by omega)).mp (lt_irrefl _)) hu')

theorem signature_equal (hp : Equivalence P) :
    (fun x y => signature L L P x = signature L L P y) = refine L P := by
  funext x y
  apply propext
  refine ⟨read_test hp,fun h => ?_⟩
  have r := (aligned_colors hp x y).mp h.2
  have v : test L L P x = test L L P y := by
    funext j z
    simp only [test,block_eq hp h.1,r]
  exact Prod.ext (congrArg stamp v) rfl

end Scene

end GIE.Lift
