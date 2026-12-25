module

public import GIReduce.Bound.Ordinary.Nonprincipal.Trace
public import GIReduce.Bound.Ordinary.Elementary.Mass

@[expose] public section

/-!
# Rounded and multiplicative charges on an executed trace

The module orders multiply exactly. Rounding each scalar separately
increases the logarithmic mass by at most a factor of two. Since
there is at most one preliminary question, its fourth power therefore
costs at most sixteen times the fourth power of the equation mass.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

variable (hu : U.group ≤ F.kernel) (he : F.Exact) {c : Rules} {r : Rates} {a : ℕ}
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (f : ∀ v : F.Request c, v.val.Reply)

variable (g : q.OrbitAnswers F w c)

open GI.Abelian.Preliminary

abbrev OrbitFamily (O : q.OrbitRows F w) := ↥(q.OrbitK F w O)

def orbitMass := total (q.orbitWeight F w)

private theorem scalar_rounding {p : ℕ} (hp : 1 < p) (n : ℕ) :
    n * Nat.clog 2 p ≤ 2 * Nat.clog 2 (p^n) := by
  have hs : 2 ^ Nat.clog 2 p ≤ p^2 := by
    rw [sq]
    exact (Binary.pow_clog_le hp).trans (Nat.mul_le_mul_right _ hp)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = (2 ^ Nat.clog 2 p)^n := by rw [Nat.mul_comm,pow_mul]
    _ ≤ (p^2)^n := Nat.pow_le_pow_left hs _
    _ = (p^n)^2 := by rw [← pow_mul,Nat.mul_comm,pow_mul]
    _ ≤ (2 ^ Nat.clog 2 (p^n))^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := by rw [← pow_mul,Nat.mul_comm]

include hn ha in
theorem orbitMass_pos : 1 ≤ q.orbitMass F w :=
  total_pos (q.orbitBase F w) (q.orbit_weight_pos F w hn ha _)

include hn in
theorem orbitMass_le : q.orbitMass F w ≤ 2 * Nat.clog 2 (Nat.card q.leaf.frame.V) := by
  rw [orbitMass,q.orbit_total F w hn,q.order]
  exact scalar_rounding v.prime.one_lt _

include hn in
theorem orbitMass_fourth :
    (q.orbitMass F w : ℝ)^4 ≤ 16 * (Nat.clog 2 (Nat.card q.leaf.frame.V) : ℝ)^4 := by
  have h₁ : (q.orbitMass F w : ℝ) ≤ 2 * (Nat.clog 2 (Nat.card q.leaf.frame.V) : ℝ) := by
    exact_mod_cast q.orbitMass_le F w hn
  exact (pow_le_pow_left₀ (by positivity) h₁ 4).trans_eq (by rw [mul_pow]; norm_num)

theorem orbitTrace_product :
    ((q.orbitTrace F w hn ha hu he H T h g).map
      (fun _ => ∏ O : q.OrbitRows F w, B.characteristic U ^ q.orbitDimension F w O)).prod ≤
      Nat.card q.leaf.frame.V := by
  rw [q.orbit_order_prod F w hn]
  have hl := q.orbitTrace_count F w hn ha hu he H T h g
  cases heq : q.orbitTrace F w hn ha hu he H T h g with
  | nil => exact Nat.card_pos
  | cons y l =>
    rw [heq,List.length_cons] at hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [this,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,le_refl]

theorem orbitTrace_fourth :
    ((q.orbitTrace F w hn ha hu he H T h g).map
      (fun _ => (q.orbitMass F w : ℝ)^4)).sum ≤
      16 * (Nat.clog 2 (Nat.card q.leaf.frame.V) : ℝ)^4 := by
  have hl := q.orbitTrace_count F w hn ha hu he H T h g
  cases heq : q.orbitTrace F w hn ha hu he H T h g with
  | nil => simp
  | cons y l =>
    rw [heq,List.length_cons] at hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simpa only [this,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
      q.orbitMass_fourth F w hn

end GI.Faithful.Ordinary.Elementary.Task
