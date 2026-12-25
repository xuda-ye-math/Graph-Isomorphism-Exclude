module

public import Mathlib.RingTheory.Jacobson.Artinian
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Elementary facts about a finite coefficient ring

An automorphism preserves every radical power. A surjective map killing
precisely the radical has a semisimple image and lifts all units.
-/

namespace GI.Position.Power

variable {B T : Type*} [Ring B] [Ring T]

theorem radical (e : B ≃+* B) {b : B} (hb : b ∈ Ring.jacobson B) :
    e b ∈ Ring.jacobson B := by
  have h := Ideal.map_jacobson_of_surjective (I := (⊥ : Ideal B))
    (f := e.toRingHom) e.surjective (RingHom.ker_coe_equiv e).le
  rw [Ideal.map_bot, Ideal.jacobson_bot] at h
  rw [← h]
  exact Ideal.mem_map_of_mem _ hb

theorem invariant (e : B ≃+* B) {b : B} {n : ℕ}
    (hb : b ∈ Ring.jacobson B ^ n) : e b ∈ Ring.jacobson B ^ n := by
  induction n generalizing b with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    rw [Submodule.pow_succ] at hb ⊢
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro a ha c hc
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih ha) (radical e hc)
    · intro a c ha hc
      rw [map_add]
      exact (Ring.jacobson B ^ n * Ring.jacobson B).add_mem ha hc

theorem multiply {a b : B} {m n : ℕ} (ha : a ∈ Ring.jacobson B ^ m)
    (hb : b ∈ Ring.jacobson B ^ n) : a*b ∈ Ring.jacobson B ^ (m+n) := by
  by_cases hn : n = 0
  · subst n
    exact (Ring.jacobson B ^ m).mul_mem_right b ha
  rw [Submodule.pow_add _ hn]
  exact Ideal.mul_mem_mul ha hb

theorem semisimple [Finite B] (p : B →+* T) (h : RingHom.ker p = Ring.jacobson B) :
    IsSemisimpleRing p.range := by
  exact ((Ideal.quotEquivOfEq h.symm).trans p.quotientKerEquivRange).isSemisimpleRing

theorem nilpotent [Finite B] {b : B} (hb : b ∈ Ring.jacobson B) :
    IsNilpotent b := by
  obtain ⟨n,hn⟩ := IsSemiprimaryRing.isNilpotent (R := B)
  have h := Ideal.pow_mem_pow hb n
  rw [hn] at h
  exact ⟨n,Ideal.mem_bot.mp h⟩

theorem units [Finite B] (p : B →+* T) (h : RingHom.ker p = Ring.jacobson B)
    (u : p.rangeˣ) : ∃ v : Bˣ, p (v : B) = ((u : p.range) : T) := by
  obtain ⟨x,hx⟩ := (u : p.range).property
  obtain ⟨y,hy⟩ := (↑u⁻¹ : p.range).property
  have hk : x*y-1 ∈ Ring.jacobson B := by
    rw [← h, RingHom.mem_ker, map_sub, map_mul, hx, hy, map_one, sub_eq_zero]
    exact congrArg Subtype.val u.mul_inv
  have he := (nilpotent hk).isUnit_one_add
  rw [add_sub_cancel] at he
  have hu := isUnit_of_mul_isUnit_left he
  exact ⟨hu.unit,(congrArg p hu.unit_spec).trans hx⟩

theorem radical_of_nil {p : B →+* T}
    (h : ∀ b, p b = 0 → IsNilpotent b) : RingHom.ker p ≤ Ring.jacobson B := by
  intro x hx
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have hy := h (y*x) (by rw [map_mul, RingHom.mem_ker.mp hx, mul_zero])
  obtain ⟨z,hz⟩ := hy.isUnit_one_add.exists_left_inv
  rw [mul_add, mul_one, ← mul_assoc, add_comm] at hz
  exact ⟨z,Ideal.mem_bot.mpr (sub_eq_zero.mpr hz)⟩

end GI.Position.Power
