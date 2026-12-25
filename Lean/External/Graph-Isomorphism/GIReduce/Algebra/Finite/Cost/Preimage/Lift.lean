module

public import GIReduce.Algebra.Finite.Cost.Preimage.Digits

@[expose] public section

/-!
# Lifting all small-prime components

Two signed powers and one multiplication combine consecutive lifts.
The permutation degree gives a factorial annihilator of the source.
The lifted value agrees exactly with the Bézout fold.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Transport

variable {G H : Type*} [Group G] [Group H] [DecidableEq H]

def combineProgram (s : ℕ) (u v : ℕ × G) : Plan G H (ℕ × G) :=
  (signed s u.2 (Nat.gcdA u.1 v.1)).bind fun x =>
  (signed s v.2 (Nat.gcdB u.1 v.1)).bind fun y =>
  (sourceMul x y).bind fun z => .done (Nat.gcd u.1 v.1,z)

def combineUnits (s : ℕ) := powUnits s + (powUnits s + 1)

variable {s t : ℕ} (hG : ∀ g : G, g^s.factorial = 1)
include hG

theorem combineProgram_spec (u v : ℕ × G) :
    Computes (H := H) (combineProgram s u v) (combine u v) (combineUnits s) := by
  unfold combineProgram combineUnits
  refine (signed_power _ _ _ (hG u.2)).bind ?_
  refine (signed_power _ _ _ (hG v.2)).bind ?_
  exact (Computes.source _ _).bind (b := 0) (Computes.done _)

def mergeProgram (s t : ℕ) (a : G × H) (y : H) : List ℕ → Plan G H (ℕ × G)
  | [] => .done (t,1)
  | r :: rs =>
    (mergeProgram s t a y rs).bind fun u =>
    (liftOne t a y r).bind fun z =>
    combineProgram s u (complementAt r t,z)

variable (ht : t ∣ s.factorial) (a : G × H) (y : H)
include ht

theorem mergeProgram_spec (rs : List ℕ) (hr : ∀ r ∈ rs, r ∈ smallPrimes s) :
    Computes (mergeProgram s t a y rs) (merge t t 1 (liftAt t a y) rs)
      (rs.length * (liftOneUnits s + combineUnits s)) := by
  induction rs with
  | nil => exact (Computes.done _).relax (Nat.zero_le _)
  | cons r rs ih =>
    rw [mergeProgram,merge,List.length_cons,Nat.succ_mul]
    refine (ih (fun j hj => hr j (List.mem_cons_of_mem _ hj))).bind ?_
    refine (liftOne_spec a y ht (hr r List.mem_cons_self)).bind ?_
    exact combineProgram_spec hG _ _

def lift (s t : ℕ) (a : G × H) (y : H) : Plan G H G :=
  (mergeProgram s t a y (smallPrimes s)).bind fun z => .done z.2

def liftUnits (s : ℕ) := (s+1) * (liftOneUnits s + combineUnits s)

theorem lift_spec :
    Computes (lift s t a y) (scalarLift s t a y) (liftUnits s) := by
  have h := mergeProgram_spec hG ht a y _ (fun _ h => h)
  apply (h.relax (Nat.mul_le_mul_right _ (smallPrimes_length _))).bind (b := 0)
  exact Computes.done _

end GI.FiniteAlgebra.ScalarProgram
