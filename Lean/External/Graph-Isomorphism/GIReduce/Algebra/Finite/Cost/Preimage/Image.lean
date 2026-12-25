module

public import GIReduce.Algebra.Finite.Cost.Preimage.Height

@[expose] public section

/-!
# Choosing a generator and order of the cyclic image

For each small prime share the maximizing pair between the order
and lift calculations. The two projections of the computed product
agree with the separate list products used by the original procedure.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Transport

variable {G H : Type*} [Group G] [CommGroup H] [DecidableEq H]

def best (s r : ℕ) : List (G × H) → Plan G H (G × H)
  | [] => .done 1
  | x :: xs =>
    (best s r xs).bind fun z =>
    (score s r z.2).bind fun a =>
    (score s r x.2).bind fun b =>
      .done (if a ≤ b then x else z)

theorem best_spec (ps : List (G × H)) {s r : ℕ} (hr : r ≤ s) :
    Computes (best s r ps) (bestPair s.factorial ps r)
      (ps.length * (scoreUnits s + scoreUnits s)) := by
  induction ps with
  | nil => exact (Computes.done _).relax (Nat.zero_le _)
  | cons x xs ih =>
    rw [best,List.length_cons,Nat.succ_mul]
    refine ih.bind ?_
    refine (score_spec _ hr).bind ?_
    refine (score_spec _ hr).bind (b := 0) ?_
    exact Computes.done _

def component (s : ℕ) (ps : List (G × H)) (r : ℕ) : Plan G H (ℕ × G × H) :=
  let n := complementAt r s.factorial
  (best s r ps).bind fun z =>
  (score s r z.2).bind fun k =>
  (spow z.1 n).bind fun x =>
  (tpow z.2 n).bind fun y =>
    .done (r^k,x,y)

def componentUnits (s g : ℕ) :=
  g * (scoreUnits s + scoreUnits s) + (scoreUnits s + (powUnits s + powUnits s))

theorem component_spec (ps : List (G × H)) {s r : ℕ} (hr : r ≤ s) :
    Computes (component s ps r) (primarySize s.factorial ps r,part s.factorial ps r)
      (componentUnits s ps.length) := by
  unfold component componentUnits
  refine (best_spec _ hr).bind ?_
  refine (score_spec _ hr).bind ?_
  refine (source_power _ (complement_small _ _)).bind ?_
  refine (target_power _ (complement_small _ _)).bind (b := 0) ?_
  exact Computes.done _

def components (s : ℕ) (ps : List (G × H)) : List ℕ → Plan G H (ℕ × G × H)
  | [] => .done 1
  | r :: rs =>
    (components s ps rs).bind fun b =>
    (component s ps r).bind fun a =>
    (sourceMul a.2.1 b.2.1).bind fun x =>
    (targetMul a.2.2 b.2.2).bind fun y =>
      .done (a.1*b.1,x,y)

theorem components_spec (ps : List (G × H)) (rs : List ℕ) {s : ℕ} (hr : ∀ r ∈ rs, r ≤ s) :
    Computes (components s ps rs)
      ((rs.map (primarySize s.factorial ps)).prod,(rs.map (part s.factorial ps)).prod)
      (rs.length * (componentUnits s ps.length + (1+1))) := by
  induction rs with
  | nil => exact (Computes.done _).relax (Nat.zero_le _)
  | cons r rs ih =>
    rw [components,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,List.length_cons,Nat.succ_mul]
    refine (ih (fun j hj => hr j (List.mem_cons_of_mem _ hj))).bind ?_
    refine (component_spec _ (hr r List.mem_cons_self)).bind ?_
    refine (Computes.source _ _).bind ?_
    exact (Computes.target _ _).bind (b := 0) (Computes.done _)

def imageUnits (s g : ℕ) := (s+1)*(componentUnits s g + (1+1))

theorem image_spec (s : ℕ) (ps : List (G × H)) :
    Computes (components s ps (smallPrimes s)) (imageOrder s ps,imagePair s ps)
      (imageUnits s ps.length) :=
  (components_spec ps _ (fun _ h => (mem_smallPrimes.mp h).2)).relax
    (Nat.mul_le_mul_right _ (smallPrimes_length _))

end GI.FiniteAlgebra.ScalarProgram
