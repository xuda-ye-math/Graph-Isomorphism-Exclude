module

public import GIReduce.Bound.Height.Second.Charges

@[expose] public section

/-!
# Summing elementary discrepancy charges

Round each binary logarithm upward independently. This loses at most
a factor of two on every module. All elementary jobs together spend
at most twelve times the mass of the original frame, including those
arising from a second copy of the entire kernel.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

private theorem ceil_pow (n : ℕ) (hn : 0 < n) : 2 ^ Nat.clog 2 n ≤ n^2 := by
  by_cases h : n = 1
  · simp [h]
  have hc := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans ?_
  rw [pow_succ,pow_two]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 2 hn.ne') (by omega)

private theorem sum_clog (l : List ℕ) (hl : ∀ n ∈ l, 0 < n) :
    2 ^ (l.map (Nat.clog 2)).sum ≤ l.prod^2 := by
  induction l with
  | nil => simp
  | cons n l ih =>
    rw [List.map_cons,List.sum_cons,pow_add,List.prod_cons,mul_pow]
    exact Nat.mul_le_mul (ceil_pow n (hl _ List.mem_cons_self))
      (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

variable {d k b : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact} {hd : 5 ≤ d}

def LateJob.equations : F.LateJob ht hd k → ℕ
  | .layer _ => 0
  | .affine q => Nat.clog 2 q.order

def Remaining.equations : F.Remaining ht hd k → ℕ
  | .direct q => q.equations
  | .rows _ => 0
  | .double _ q => q.equations

variable (F ht hd) (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ)

theorem late_equations (f : F.LateAnswers ht hd k) :
    (((F.late ht hd A ha fee).requests f).map LateJob.equations).sum ≤ 4*F.taskMass := by
  rw [F.late_requests,List.map_append,List.sum_append,List.map_map,List.map_map]
  have h0 : ((F.lateTrace ht hd fee f).map (LateJob.equations ∘ LateJob.layer (hd := hd) (k := k))).sum = 0 := by
    simp [Function.comp_def,LateJob.equations]
  rw [h0,zero_add]
  let l := (F.affineTrace ht hd A ha fee f).map Call.order
  have hp : ∀ n ∈ l, 0 < n := by
    intro n hn
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hn
    exact Nat.card_pos
  have he := (sum_clog l hp).trans
    (Nat.pow_le_pow_left ((F.affine_product ht hd A ha fee f).trans F.abelian_card) 2)
  rw [← pow_mul,show 2*F.taskMass*2 = 4*F.taskMass by omega] at he
  unfold l at he
  rw [List.map_map] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

theorem layers_equations (f : F.Services ht hd k) :
    (((F.layers ht hd A ha fee).requests f).map Remaining.equations).sum ≤ 12*F.taskMass := by
  apply (F.layers_sum ht hd A ha fee f Remaining.equations
    (u := 4*F.taskMass) (r := 0) (v := 8*F.taskMass)
    (F.late_equations ht hd A ha fee _) (fun _ => le_rfl) ?_).trans (by omega)
  intro z
  apply ((F.originalFrame z).late_equations (F.original_top ht z) hd A ha fee _).trans
  have := F.original_mass_le z
  omega

end GI.Faithful.Ordinary.Frame
