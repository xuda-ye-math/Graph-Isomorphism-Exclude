module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Run
public import GIReduce.Table.Fixed.Estimates.Search.Units
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# Prices for the relative radical procedure

The ledger uses the table solver's sift and atom charges. A degree-m
permutation cover uses at most m squared ambient generators. Equality
in the target at an image generator is a single test, whose application
cost is accounted for separately at the linear frame.
-/

namespace GI.Vector.Homogeneous.Terminal.Radical

open GI.Tables GI.Tables.Fixed GI.Bound GI.Quartic GI.Service
open GI.Vector.Homogeneous.Split.Atoms

variable {d m n : ℕ}

def roundCost (d m : ℕ) :=
  AtomSearch.units m + (m^2 + 8) * SplitWork.probe m +
    (AtomSearch.traverse m (budget d m) + (m + budget d m + 1)^12) * SplitWork.probe m

def computeCost (d m : ℕ) := (m^2 + 1)^2 * roundCost d m

def computePrice : Monomial := ⟨320,320⟩

theorem envelope (hd : 5 ≤ d) (hn : 16 ≤ n) :
    16 ≤ workScale d * n ∧ n ≤ workScale d * n ∧ d ≤ workScale d * n ∧
    d.factorial ≤ workScale d * n := by
  have hw := Nat.le_mul_of_pos_left n (work_pos d)
  have hs := (request_le_work d).trans
    (Nat.le_mul_of_pos_right _ (show 0 < n by omega))
  exact ⟨hn.trans hw,hw,((Nat.le_add_right d 2).trans (degree_le_request hd)).trans hs,
    (factorial_le_request d).trans hs⟩

theorem rounds {W : ℕ} (hW : 16 ≤ W) (hm : m ≤ W^6) (hf : d.factorial ≤ W) :
    roundCost d m ≤ W^290 := by
  have h₂ := (by decide : 2 ≤ 16).trans hW
  have hw := hW.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)
  have hb : budget d m ≤ W^13 :=
    Size.mul ((Nat.pow_le_pow_left hm 2).trans_eq (pow_mul W 6 2).symm) (Size.one hf)
  have hl : AtomSearch.letters m ≤ W^18 :=
    (AtomSearch.letters_bound hw hm).trans_eq (pow_mul W 6 3).symm
  have hu : AtomSearch.units m ≤ W^192 :=
    (AtomSearch.units_bound hw hm).trans_eq (pow_mul W 6 32).symm
  have hp : SplitWork.probe m ≤ W^72 :=
    (AtomSearch.probe_bound hw hm).trans_eq (pow_mul W 6 12).symm
  have ht := Size.mul hb hl
  have hc : AtomSearch.traverse m (budget d m) ≤ W^75 := by
    rw [AtomSearch.traverse,sq]
    exact Size.mul hb (Size.mul ht ht)
  have hs : m + budget d m + 1 ≤ W^15 :=
    Size.plus h₂ (Size.plus h₂ hm hb) (Size.one (by omega))
  have hg : (m + budget d m + 1)^12 ≤ W^180 :=
    (Nat.pow_le_pow_left hs _).trans_eq (pow_mul W 15 12).symm
  have ha : m^2 + 8 ≤ W^13 := Size.plus h₂
    ((Nat.pow_le_pow_left hm 2).trans_eq (pow_mul W 6 2).symm) (Size.one (by omega))
  exact Size.up h₂ (Size.plus h₂ (Size.plus h₂ hu (Size.mul ha hp))
    (Size.mul (Size.plus h₂ hc hg) hp)) (by decide)

theorem compute_priced (hd : 5 ≤ d) (hn : 16 ≤ n) (hm : m ≤ n^6) :
    computeCost d m ≤ computePrice.eval (workScale d) n := by
  obtain ⟨hw,hnw,_,hf⟩ := envelope hd hn
  let W := workScale d * n
  have h₂ := (by decide : 2 ≤ 16).trans hw
  have h := hm.trans (Nat.pow_le_pow_left hnw 6)
  have ha : m^2 + 1 ≤ W^13 := Size.plus h₂
    ((Nat.pow_le_pow_left h 2).trans_eq (pow_mul W 6 2).symm) (Size.one (by omega))
  rw [computePrice,Monomial.eval,← mul_pow]
  exact Size.up h₂ (Size.mul ((Nat.pow_le_pow_left ha 2).trans_eq (pow_mul W 13 2).symm)
    (rounds hw h hf)) (by decide)

end GI.Vector.Homogeneous.Terminal.Radical
