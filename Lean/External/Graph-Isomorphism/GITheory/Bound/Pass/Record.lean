module

public import GITheory.Bound.Tasks.Count
public import GITheory.Bound.Cost.Polynomial

@[expose] public section

/-!
# I2. Local domains between resets

A record carries the current maximum part size, the actual list of local
sizes and the structural mass. Each retained part takes at least one unit
of mass. Principal supporters may increase the width by j, but their new
mass is paid for j times in the source layer.
-/

namespace GI.Tasks

open GI.Bound

structure Record where
  label : Label
  mass : ℝ
  width : ℕ
  parts : List ℕ
  each : ∀ s ∈ parts, s ≤ width
  retained : (parts.length : ℝ) ≤ mass

namespace Record

variable {x y z : Record} {W : ℕ}

noncomputable def volume (x : Record) := (x.width : ℝ) * x.mass

theorem nonneg (x : Record) : 0 ≤ x.mass := le_trans (Nat.cast_nonneg _) x.retained

theorem volume_nonneg (x : Record) : 0 ≤ x.volume :=
  mul_nonneg (Nat.cast_nonneg _) x.nonneg

private theorem sum_parts (w : ℕ) (l : List ℕ) (h : ∀ s ∈ l, s ≤ w) :
    l.sum ≤ w * l.length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm (w * _)]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem degree_le (x : Record) : (x.parts.sum : ℝ) ≤ x.volume := by
  apply le_trans _ (mul_le_mul_of_nonneg_left x.retained (Nat.cast_nonneg x.width))
  exact_mod_cast sum_parts x.width x.parts x.each

/-- W bounds a newly numbered part. Ordinary and principal edges have
different assumptions. Transfers are the unchanged part on V edges. -/
inductive Move (W : ℕ) (x y : Record) : Prop where
  | reset (newPart : y.width ≤ W)
  | quotient (kind : x.label.kind ≠ .vector)
      (width : y.width ≤ x.width) (mass : y.mass ≤ 2 ^ 18 * x.mass)
  | principal (kind : x.label.kind ≠ .vector) (j : ℕ) (charge : ℝ)
      (width : y.width ≤ j * x.width) (mass : y.mass ≤ charge)
      (support : j * charge ≤ 2048 * x.mass)
  | transfer (width : y.width ≤ x.width) (mass : y.mass ≤ x.mass)

theorem transfer_bound (hs : y.width ≤ x.width) (hm : y.mass ≤ x.mass) :
    y.volume ≤ x.volume :=
  mul_le_mul (by exact_mod_cast hs) hm y.nonneg (Nat.cast_nonneg _)

theorem principal_bound {j : ℕ} {c : ℝ} (hs : y.width ≤ j * x.width)
    (hm : y.mass ≤ c) (hc : j * c ≤ 2048 * x.mass) :
    y.volume ≤ 2 ^ 12 * x.volume := by
  have h : 2048 * x.mass ≤ 2 ^ 12 * x.mass :=
    mul_le_mul_of_nonneg_right (by norm_num) x.nonneg
  calc
    y.volume ≤ (j * (x.width : ℝ)) * c :=
      mul_le_mul (by exact_mod_cast hs) hm y.nonneg (by positivity)
    _ = (j * c) * x.width := by rw [mul_right_comm]
    _ ≤ (2 ^ 12 * x.mass) * x.width :=
      mul_le_mul_of_nonneg_right (le_trans hc h) (Nat.cast_nonneg _)
    _ = _ := by rw [mul_assoc, mul_comm x.mass]; rfl

/-- The ordinary quotient keeps its width. The whole allowance is
therefore used once on its new mass. -/
theorem quotient_bound (hs : y.width ≤ x.width) (hm : y.mass ≤ 2 ^ 18 * x.mass) :
    y.volume ≤ 2 ^ 18 * x.volume := by
  unfold volume
  rw [mul_left_comm (2 ^ 18 : ℝ)]
  exact mul_le_mul (by exact_mod_cast hs) hm y.nonneg (Nat.cast_nonneg _)

theorem move_bound (h : Move W x y) :
    y.width ≤ W ∨ y.volume ≤ (2 ^ 18) ^ x.label.counted * x.volume := by
  cases h with
  | reset h => exact Or.inl h
  | quotient hk hs hm =>
    right
    rw [Label.counted, ite_eq_right hk, pow_one]
    exact quotient_bound hs hm
  | principal hk j c hs hm hc =>
    right
    rw [Label.counted, ite_eq_right hk, pow_one]
    exact (principal_bound hs hm hc).trans
      (mul_le_mul_of_nonneg_right (by norm_num) x.volume_nonneg)
  | transfer hs hm =>
    exact Or.inr (le_trans (transfer_bound hs hm)
      (le_mul_of_one_le_left x.volume_nonneg (one_le_pow₀ (by norm_num))))

/-- Membership in the same task tree supplies *each* reset mass bound. -/
inductive Reaches (t : TaskTree) (W : ℕ) : Record → Record → Prop where
  | start (x : Record) (root : x.label = t.label) (mass : x.mass = t.mass)
      (width : x.width ≤ W) : Reaches t W x x
  | next {x y z : Record} (earlier : Reaches t W x y) (step : Label.Step z.label y.label)
      (change : Move W y z) (mass : t.HasMass z.mass) : Reaches t W x z

variable {t : TaskTree}

theorem root_label (h : Reaches t W x y) : x.label = t.label := by
  induction h with
  | start hl _ _ => exact hl
  | next _ _ _ _ ih => exact ih

theorem growth (h : Reaches t W x y) {M : ℝ}
    (hm : ∀ m, t.HasMass m → m ≤ M) :
    y.label.rank ≤ x.label.rank ∧
      y.volume ≤ (2 ^ 18) ^ (x.label.rank - y.label.rank) * ((W : ℝ) * M) := by
  have reset (r : Record) (hw : r.width ≤ W) (hr : t.HasMass r.mass) :
      r.volume ≤ (W : ℝ) * M :=
    mul_le_mul (by exact_mod_cast hw) (hm _ hr) r.nonneg (Nat.cast_nonneg _)
  induction h with
  | start _ he hw =>
    rw [Nat.sub_self, pow_zero, one_mul]
    refine ⟨le_rfl, reset x hw ?_⟩
    rw [he]
    cases t
    exact .root
  | @next y z _ hs he hx ih =>
    have hr := Label.step_rank hs
    obtain ⟨hq, hv⟩ := ih
    refine ⟨by omega, ?_⟩
    rcases move_bound he with hw | hw
    · have hz := reset z hw hx
      exact le_trans hz (le_mul_of_one_le_left (le_trans z.volume_nonneg hz)
        (one_le_pow₀ (by norm_num)))
    · apply le_trans hw
      apply le_trans (mul_le_mul_of_nonneg_left hv (by positivity))
      rw [← mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
        (mul_nonneg (Nat.cast_nonneg _) (le_trans z.nonneg (hm _ hx)))

end Record

end GI.Tasks
