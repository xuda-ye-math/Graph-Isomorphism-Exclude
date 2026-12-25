module

public import Isomorphism.LogSquared.FrameRAM.CatalogLoop

@[expose] public section

/-! # Uniform state bounds across the prime and pass loops -/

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

variable {n b : ℕ} (u : G →* Perm n) (hf : Function.Injective u)
    (hs : s.length ≤ b) (hb : n*n ≤ b)

include u hf hs hb in
theorem pass_space (k : ℕ) : (C.pass s k).length ≤ b := by
  cases k with
  | zero => exact hs
  | succ k => exact (C.length _ _ u hf).trans hb

include u hf hs hb in
theorem space (k : ℕ) : (C.repeatPass s n k).length ≤ b := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [repeatPass,Function.iterate_succ_apply']
    exact C.pass_space _ u hf ih hb n

theorem enough {n : ℕ} (u : G →* Perm n) (hf : Function.Injective u) :
    Group.IsSolvable (C.K ⊓ listGroup (C.repeatPass s n (n*n)) : Subgroup G) := by
  let _ := Finite.of_injective _ hf
  have hd := Subgroup.card_dvd_of_injective u hf
  rw [Nat.card_perm,Nat.card_fin] at hd
  apply C.solves s n hd
  have h := (listGroup s).card_le_card_group.trans (Nat.le_of_dvd (Nat.factorial_pos n) hd)
  refine (h.trans (Nat.factorial_le_pow _)).trans_lt ?_
  rw [pow_succ, pow_mul]
  exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) n).trans_lt
    (by have : 0 < (2^n)^n := by positivity
        omega)

end Catalog
end LocalSylow

end GI.LogSquared.FrameRAM
end
