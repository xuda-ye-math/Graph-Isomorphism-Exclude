module

public import Isomorphism.LogSquared.FrameRAM.CatalogRun

@[expose] public section

/-! # Scan all primes up to the permutation degree without primality branches -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Subgroup
namespace LocalSylow
variable {G : Type} [Group G]


namespace Catalog
open scoped _root_.Classical
open GI.Supplement
variable (C : Catalog G) (s : List G) 

def pass : ℕ → List G
  | 0 => s
  | k+1 => C.update (pass k) (k+2).minFac

theorem tested (k : ℕ) : (k+2).minFac.Prime := Nat.minFac_prime (by omega)

variable [Finite G]
theorem pass_le (k : ℕ) : listGroup (C.pass s k) ≤ listGroup s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pass,C.update_spec _ _ (tested k)]
    exact (step_le _ _ _ _).trans ih

theorem pass_join (k : ℕ) :
    listGroup (C.pass s k) ⊔ C.K = listGroup s ⊔ C.K := by
  have _ := C.normal
  induction k with
  | zero => rfl
  | succ k ih => rw [pass,C.update_spec _ _ (tested k),step_sup,ih]

theorem unchanged (k : ℕ) (e : listGroup (C.pass s k) = listGroup s)
    (j : ℕ) (hj : j < k) :
    GI.Supplement.step C.K C.choice (listGroup s) (j+2).minFac = listGroup s := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pass,C.update_spec _ _ (tested k)] at e
    have a : listGroup (C.pass s k) = listGroup s :=
      le_antisymm (C.pass_le s k) (e.ge.trans (step_le _ _ _ _))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact ih a h
    rwa [a] at e

theorem fixed {n : ℕ} (hd : Nat.card G ∣ n.factorial)
    (e : listGroup (C.pass s n) = listGroup s) :
    Group.IsNilpotent (C.K.subgroupOf (listGroup s)) := by
  apply nilpotent_of_fixed C.K C.choice n hd
  intro p hp
  by_cases h : p.Prime
  · have h2 := h.two_le
    have a := C.unchanged s n e (p-2) (by omega)
    rwa [Nat.sub_add_cancel h2,h.minFac_eq] at a
  rw [GI.Supplement.step,ite_eq_right h]

end Catalog
end LocalSylow

end GI.LogSquared.FrameRAM
end
