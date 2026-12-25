module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Traversal.Limits

@[expose] public section

/-!
# A telescoping bound for the number of stack transitions

At width q there are at most n²q trial subcalls, each on q rows,
and one more call on at most n rows. Bound an n-row subcomputation
by (n+1)² times its remaining multiplier. A factor q⁶ pays for the
subcalls, the suspended frames and both dispatches. These factors
multiply to the sixth power of the index of the whole interval.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

def steps (n t : ℕ) := (n+1)^2*t

theorem steps_mono {m n t u : ℕ} (h : m ≤ n) (g : t ≤ u) : steps m t ≤ steps n u :=
  Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2) g

theorem steps_pos (n : ℕ) {t : ℕ} (h : 1 ≤ t) : 1 ≤ steps n t :=
  Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) h

theorem trial_steps {q t : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) :
    2 + (1 + steps q t) ≤ 5*q^2*t := by
  have h := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by omega : q+1 ≤ 2*q) 2)
  have hd : 3 ≤ q^2*t := (by decide : 3 ≤ 2^2*1).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left hq _) ht)
  unfold steps
  rw [show (2*q)^2*t = 4*(q^2*t) by ring] at h
  rw [Nat.mul_assoc 5]
  omega

theorem sixth {q : ℕ} (h : 2 ≤ q) : 5*q^3+3 ≤ q^6 := by
  have hq : 8 ≤ q^3 := Nat.pow_le_pow_left h 3
  have he : 8*q^3 ≤ q^6 := by
    rw [show q^6 = q^3*q^3 by ring]
    exact Nat.mul_le_mul_right _ hq
  omega

theorem pay {m n q t : ℕ} (hm : m ≤ n) (hq : 2 ≤ q) (ht : 1 ≤ t) :
    1 + (m*m*q*(2 + (1 + steps q t)) + (1 + steps m t)) ≤
      steps n (q^6*t) := by
  have hle : m ≤ n+1 := hm.trans (Nat.le_succ _)
  have child := Nat.mul_le_mul (Nat.mul_le_mul_right q (Nat.mul_le_mul hle hle))
    (trial_steps hq ht)
  have h := steps_mono hm (le_refl t)
  have hp := steps_pos n ht
  calc
    _ ≤ (n+1)*(n+1)*q*(5*q^2*t) + 3*steps n t := by omega
    _ = steps n ((5*q^3+3)*t) := by unfold steps; ring
    _ ≤ _ := steps_mono le_rfl (Nat.mul_le_mul_right t (sixth hq))

theorem bill {I : Type} (l : List I) (n : ℕ) :
    charges (fun _ => n) l = l.length*(2+n) := by
  induction l with
  | nil => simp [charges]
  | cons i l ih =>
    unfold charges at ih ⊢
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]


end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

