module

public import GIReduce.Table.Fibers.Solve

@[expose] public section

/-!
# Cost of the orbit-by-orbit solver

On an orbit of size k the Boolean action has 2^k points. No permutations
of that domain are enumerated. The charged units reserve an orbit
computation, a stabilizer computation and membership tests for each list
entry. Their per-operation factor may be any fixed polynomial in the
input size and the current action degree.
-/

namespace GI.Tables.Fibers

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s n : ℕ} (R : Numbered d s G)
    (ρ : RightAction G (Fin n)) (c : Fin n → ℕ)

def width (i : Fin n) :=
  if Constant R ρ c i then 1
  else if Unique R ρ c i then n
  else 2 ^ (points R ρ i).card

/-- The guard uses arithmetic on the orbit lengths. -/
def Eligible (K : ℕ) : Prop :=
  ∀ i, Constant R ρ c i ∨ Unique R ρ c i ∨ (points R ρ i).card ≤ K

instance (K : ℕ) : Decidable (Eligible R ρ c K) :=
  inferInstanceAs (Decidable (∀ i, Constant R ρ c i ∨ Unique R ρ c i ∨ (points R ρ i).card ≤ K))

theorem all_eligible {K : ℕ} (h : n ≤ K) : Eligible R ρ c K :=
  fun i => Or.inr (Or.inr (le_trans (points_le R ρ i) h))

theorem width_le {K D : ℕ} (he : Eligible R ρ c K) (hD : 2 ^ K ≤ D) (hn : n ≤ D) (i : Fin n) :
    width R ρ c i ≤ D := by
  unfold width
  split
  · exact le_trans (Nat.one_le_pow _ _ (by decide)) hD
  rename_i hx
  split
  · exact hn
  rename_i hy
  exact le_trans (Nat.pow_le_pow_right (by decide) (((he i).resolve_left hx).resolve_left hy)) hD

theorem raw_length (i : Fin n) (l : List G) :
    (raw R ρ c i l).length ≤ width R ρ c i * (2 * l.length) := by
  unfold raw width
  split_ifs
  · omega
  · simpa only [Fintype.card_fin] using Sift.stabilizerList_length ρ i l
  · rw [← labels_card]
    exact Sift.stabilizerList_length _ _ _

def unit (N e w k : ℕ) := (3 + w + k) * (N + w) ^ e

theorem unit_le {D N w k e : ℕ} (hd : 16 ≤ D) (hN : N ≤ D) (hw : w ≤ D) (hk : k ≤ D ^ 4) :
    unit N e w k ≤ D ^ (5 + 2 * e) := by
  have hm := Nat.mul_le_mul_left D hd
  have hw' : N + w ≤ D ^ 2 := by rw [Nat.pow_two]; omega
  have hu := Nat.le_self_pow (by decide : 4 ≠ 0) D
  have hv := Nat.mul_le_mul_left (D ^ 4) hd
  have hk' : 3 + w + k ≤ D ^ 5 := by rw [Nat.pow_succ D 4]; omega
  rw [unit, Nat.pow_add, Nat.pow_mul]
  exact Nat.mul_le_mul hk' (Nat.pow_le_pow_left hw' _)

variable (N e : ℕ)

/-- Process the entries once, retaining a charge alongside the current list. -/
def run : List (Fin n) → List G → List G × ℕ
  | [], l => (l, 0)
  | i :: js, l =>
    let z := raw R ρ c i l
    let t := run js (compress R z)
    (t.1, unit N e (width R ρ c i) z.length + t.2)

theorem run_eq (js : List (Fin n)) (l : List G) :
    (run R ρ c N e js l).1 = process R ρ c js l := by
  induction js generalizing l with
  | nil => rfl
  | cons i js ih => exact ih _

variable {N} {D K : ℕ}

theorem step_length (hD : 16 ≤ D) (hs : s ≤ D)
    (i : Fin n) (hw : width R ρ c i ≤ D) (l : List G) (hl : l.length ≤ s ^ 2) :
    (raw R ρ c i l).length ≤ D ^ 4 := by
  apply le_trans (raw_length _ _ _ _ _)
  exact Size.mul (Size.one hw) (Size.mul (Size.one (by omega : 2 ≤ D))
    (le_trans hl (Nat.pow_le_pow_left hs _)))

theorem run_cost (hD : 16 ≤ D) (hN : N ≤ D) (hs : s ≤ D) (hn : n ≤ D)
    (hk : 2 ^ K ≤ D) (he : Eligible R ρ c K)
    (js : List (Fin n)) (l : List G) (hl : l.length ≤ s ^ 2) :
    (run R ρ c N e js l).2 ≤ js.length * D ^ (5 + 2 * e) := by
  induction js generalizing l with
  | nil => simp [run]
  | cons i js ih =>
    have hw := width_le R ρ c he hk hn i
    rw [run, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * D ^ _)]
    exact Nat.add_le_add
      (unit_le hD hN hw (step_length R ρ c hD hs i hw l hl)) (ih _ (compress_length _ _))

/-- Initial membership tests, orbit checks and the final generator write. -/
def charged (N : ℕ) : List G × ℕ :=
  let z := run R ρ c N e (List.finRange n) (compress R R.gens)
  (z.1, unit N e n (R.gens.length + n + s ^ 2) + z.2)

theorem charged_eq (N : ℕ) : (charged R ρ c e N).1 = solve R ρ c :=
  run_eq R ρ c N e _ _

theorem charged_cost (hD : 16 ≤ D) (hN : N ≤ D) (hs : s ≤ D) (hn : n ≤ D)
    (hg : R.gens.length ≤ D) (hk : 2 ^ K ≤ D) (he : Eligible R ρ c K) :
    (charged R ρ c e N).2 ≤ D ^ (7 + 2 * e) := by
  have hl : R.gens.length + n + s ^ 2 ≤ D ^ 4 := by
    have h₂ := Nat.pow_le_pow_left hs 2
    have h₃ := Nat.mul_le_mul_left D hD
    have h₄ := Nat.mul_le_mul_left (D * D) hD
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < D) (by decide : 3 ≤ 4))
    rw [Nat.pow_succ D 2]
    simp only [Nat.pow_two] at h₂ ⊢
    omega
  have hr := run_cost R ρ c e hD hN hs hn hk he (List.finRange n) _ (compress_length R R.gens)
  rw [List.length_finRange] at hr
  apply le_trans (Nat.add_le_add (unit_le hD hN hn hl) hr)
  rw [show 7 + 2 * e = 2 + (5 + 2 * e) by omega, Nat.pow_add D 2, Nat.add_comm _ (n * _),
    ← Nat.succ_mul]
  apply Nat.mul_le_mul_right
  have h₂ := Nat.mul_le_mul_left D hD
  rw [Nat.pow_two]
  omega

end GI.Tables.Fibers
