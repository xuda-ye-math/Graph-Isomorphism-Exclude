module

public import GITheory.Auxiliary.SingleExponential.Components.Aggregate.Endpoint

@[expose] public section

/-!
# Intersecting annihilators by one multiplication

The rows of a cover fiber belong to distinct rectangles. Multiplying
their sum by a corner coefficient still leaves them in distinct
rectangles. Its kernel therefore cuts out the entire intersection.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Aggregate

open GI.Auxiliary.Residue Ideals Module

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]
    (P R : Family F G W) (d : Hand)

variable (i : (vertex P R d).Center) {T : Type*} [Fintype T]
    (w : T → Address P R) (x : W)

def total := ∑ j, cut P R (w j) x

def test : Corner i →ₗ[F] W :=
  (action F d (total P R w x)).comp
    ((vertex P R d).coeff.val.toLinearMap.comp (inject F i))

def space := LinearMap.ker (test P R d i w x)

theorem test_apply (a : Corner i) :
    test P R d i w x a = act d (total P R w x) a.val.val := by
  cases d <;> rfl

theorem stable_space : stable d (space P R d i w x) := by
  intro a ha b
  rw [space,LinearMap.mem_ker,test_apply] at ha ⊢
  cases d
  · change total P R w x * (a.val.val * b.val.val) = 0
    rw [← mul_assoc,show total P R w x * a.val.val = 0 from ha,zero_mul]
  · change b.val.val * a.val.val * total P R w x = 0
    rw [mul_assoc,show a.val.val * total P R w x = 0 from ha,mul_zero]

variable {P R x} {V : Submodule F W} (h : Invariant P R V) (hx : x ∈ V)

def parts : Corner i →ₗ[F] (∀ j, piece P R V (w j)) :=
  LinearMap.pi fun j =>
    ((action F d (cut P R (w j) x)).comp
      ((vertex P R d).coeff.val.toLinearMap.comp (inject F i))).codRestrict _
        (fun a => by
          have u := preserves d h (h.cut_mem (w j) hx) a.val
          cases d <;> exact u)

omit [Fintype T] in
theorem parts_apply (a : Corner i) (j : T) :
    (parts d i w h hx a j).val = act d (cut P R (w j) x) a.val.val := by
  cases d <;> rfl

theorem assemble_parts (a : Corner i) :
    (assemble P R V w (parts d i w h hx a)).val = test P R d i w x a := by
  change ∑ j, (parts d i w h hx a j).val = _
  simp only [parts_apply,test_apply,total]
  cases d
  · exact (Finset.sum_mul ..).symm
  · exact (Finset.mul_sum ..).symm

include h hx in
theorem mem (hw : Function.Injective w) (a : Corner i) :
    a ∈ space P R d i w x ↔ ∀ j, act d (cut P R (w j) x) a.val.val = 0 := by
  rw [space,LinearMap.mem_ker,← assemble_parts d i w h hx]
  constructor
  · intro e j
    rw [← parts_apply d i w h hx,← recover P R V w hw,e,cut,mul_zero,zero_mul]
  · intro e
    change ∑ j, (parts d i w h hx a j).val = 0
    exact Finset.sum_eq_zero fun j _ => (parts_apply d i w h hx a j).trans (e j)

include h hx in
theorem proper [Nonempty T] (hw : Function.Injective w)
    (hi : ∀ j, label P R d (w j) = i) (hn : ∀ j, cut P R (w j) x ≠ 0) :
    space P R d i w x ≠ ⊤ := by
  intro e
  have ht : 1 ∈ space P R d i w x := by rw [e]; trivial
  obtain ⟨j⟩ := ‹Nonempty T›
  have t := (mem d i w h hx hw 1).mp ht j
  change act d (cut P R (w j) x) i.val.val = 0 at t
  rw [← hi j,identity d (h.cut_mem (w j) hx)] at t
  exact hn j t

include h hx in
theorem positive [Module.Finite F W]
    (hs : ∑ j, finrank F (piece P R V (w j)) < finrank F (Corner i)) :
    space P R d i w x ≠ ⊥ := by
  intro e
  have hi : Function.Injective (parts d i w h hx) := by
    intro a b hab
    apply LinearMap.ker_eq_bot.mp e
    rw [← assemble_parts d i w h hx,← assemble_parts d i w h hx,hab]
  have r := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi_fintype] at r
  exact hs.not_ge r

end GI.Auxiliary.SingleExponential.Components.Aggregate
