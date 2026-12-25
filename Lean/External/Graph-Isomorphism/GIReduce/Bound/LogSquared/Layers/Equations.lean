module

public import GIReduce.Bound.LogSquared.Layers.Charges

@[expose] public section

/-!
# Summing elementary discrepancy charges

Round each binary logarithm upward independently. This loses at most
a factor of two on every module. All elementary jobs together spend
at most twelve times the mass of the original frame, including those
arising from a second copy of the entire kernel.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Faithful.Ordinary.Frame

open GI.LogSquared.Affine
open GI.Faithful.Inflated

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

variable {d : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact} {hd : 5 ≤ d}

def RawLateJob.equations : F.RawLateJob ht hd → ℕ
  | .layer _ => 0
  | .affine q => Nat.clog 2 q.order

def RawRemaining.equations : F.RawRemaining ht hd → ℕ
  | .direct q => q.equations
  | .rows _ => 0
  | .double _ q => q.equations

variable (F ht hd) (fee : ℕ)

theorem rawLate_equations (f : F.RawLateAnswers ht hd) :
    (((F.rawLate ht hd fee).requests f).map RawLateJob.equations).sum ≤ 4*F.taskMass := by
  rw [F.rawLate_requests,List.map_append,List.sum_append,List.map_map,List.map_map]
  have h0 : ((F.rawLateTrace ht hd fee f).map (RawLateJob.equations ∘ RawLateJob.layer (hd := hd))).sum = 0 := by
    simp [Function.comp_def,RawLateJob.equations]
  rw [h0,zero_add]
  let l := (F.rawAffineTrace ht hd fee f).map Raw.Item.order
  have hp : ∀ n ∈ l, 0 < n := by
    intro n hn
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hn
    exact Nat.card_pos
  have he := (sum_clog l hp).trans
    (Nat.pow_le_pow_left ((F.rawAffine_product ht hd fee f).trans F.abelian_card) 2)
  rw [← pow_mul,show 2*F.taskMass*2 = 4*F.taskMass by omega] at he
  unfold l at he
  rw [List.map_map] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

theorem rawLayers_equations (f : F.RawServices ht hd) :
    (((F.rawLayers ht hd fee).requests f).map RawRemaining.equations).sum ≤ 12*F.taskMass := by
  apply (F.rawLayers_sum ht hd fee f RawRemaining.equations
    (u := 4*F.taskMass) (r := 0) (v := 8*F.taskMass)
    (F.rawLate_equations ht hd fee _) (fun _ => le_rfl) ?_).trans (by omega)
  intro z
  apply ((F.originalFrame z).rawLate_equations (F.original_top ht z) hd fee _).trans
  have := F.original_mass_le z
  omega

end GI.Faithful.Ordinary.Frame
end
