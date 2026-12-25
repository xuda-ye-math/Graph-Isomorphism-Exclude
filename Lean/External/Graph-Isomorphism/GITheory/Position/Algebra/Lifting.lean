module

public import GITheory.Position.Algebra.Reduction

@[expose] public section

/-!
# Lifting through a terminating filtration

A mixed commutator raises the depth by one and retains the whole perfect
image. At the terminal layer there is a surjective lift acting trivially.
-/

namespace GI.Position.LiftCover

open scoped commutatorElement

universe u v

variable {E R : Type*} {S : Type u} [Group E] [Group S] [Ring R] (M : LiftCover E S R)

def congruent (n : ℕ) : Subgroup E where
  carrier := {g | M.act g - 1 ∈ M.layer n}
  one_mem' := by change M.act 1 - 1 ∈ M.layer n; simp
  mul_mem' {g h} hg hh := by
    change M.act (g*h) - 1 ∈ M.layer n
    change M.act g - 1 ∈ M.layer n at hg
    change M.act h - 1 ∈ M.layer n at hh
    have hc := (M.layer n).add_mem
      (M.layer_mul (m := n) (n := 0) hg (M.act_mem h)) hh
    rw [sub_mul, one_mul, sub_add_sub_cancel, ← map_mul] at hc
    exact hc
  inv_mem' {g} hg := by
    change M.act g⁻¹ - 1 ∈ M.layer n
    change M.act g - 1 ∈ M.layer n at hg
    have hc := (M.layer n).neg_mem
      (M.layer_mul (m := n) (n := 0) hg (M.act_mem g⁻¹))
    rw [sub_mul, M.cancel, one_mul, neg_sub] at hc
    exact hc

theorem bracket (m n : ℕ) :
    ⁅M.congruent m,M.congruent n⁆ ≤ M.congruent (m+n) := by
  refine Subgroup.commutator_le.mpr ?_
  intro g hg h hh
  change M.act g - 1 ∈ M.layer m at hg
  change M.act h - 1 ∈ M.layer n at hh
  have hrev := M.layer_mul hh hg
  rw [Nat.add_comm] at hrev
  have ha := (M.layer _).sub_mem (M.layer_mul hg hh) hrev
  have he (a b : R) : (a-1)*(b-1) - (b-1)*(a-1) = a*b-b*a := by
    simp only [sub_mul,mul_sub, one_mul, mul_one]
    abel
  rw [he] at ha
  have hb := M.layer_mul (M.layer_mul ha (M.act_mem g⁻¹)) (M.act_mem h⁻¹)
  rw [sub_mul, M.right_cancel, sub_mul, M.cancel] at hb
  change M.act ⁅g,h⁆ - 1 ∈ M.layer (m+n)
  rw [commutatorElement_def, map_mul, map_mul, map_mul]
  exact hb

variable {K : Subgroup S} [Group.IsPerfect K]

theorem deepen (H : Subgroup E) (hH : H.map M.q = K) (hh : H ≤ M.congruent 1)
    (n : ℕ) : ∃ D : Subgroup E, D.map M.q = K ∧ D ≤ M.congruent n := by
  induction n with
  | zero =>
    refine ⟨H,hH,fun x _ => ?_⟩
    exact (M.layer 0).sub_mem (M.act_mem x) M.total.one_mem
  | succ n ih =>
    obtain ⟨D,hd,hle⟩ := ih
    refine ⟨⁅D,H⁆,?_,(Subgroup.commutator_mono hle hh).trans (M.bracket _ _)⟩
    rw [Subgroup.map_commutator, hd, hH, Subgroup.commutator_eq_self]

theorem lift_kernel [Finite R] (H : Subgroup E) (hH : H.map M.q = K) (hh : H ≤ M.congruent 1) :
    K ≤ M.act.ker.map M.q := by
  obtain ⟨n,hn⟩ := M.terminal
  obtain ⟨D,hd,hle⟩ := M.deepen H hH hh n
  rw [← hd]
  refine Subgroup.map_mono (fun g hg => MonoidHom.mem_ker.mpr (sub_eq_zero.mp ?_))
  exact hn _ (hle hg)

theorem mem_of_kernel {g : E} (hg : M.q g ∈ M.act.ker.map M.q) : M.act g ∈ M.B := by
  obtain ⟨x,hx,he⟩ := hg
  have h := M.kernel (g*x⁻¹) (by rw [map_mul, map_inv, he, mul_inv_cancel])
  rw [map_mul, MonoidHom.mem_ker.mp (M.act.ker.inv_mem hx), mul_one] at h
  exact h

theorem separate [Finite R] [Finite S] {A X : Type v} [Group A] [Fintype X] [DecidableEq X]
    (base : DoubleTest.{u,v}) (f : S →* Wreath A X) (hf : Function.Injective f)
    (I : Finset X) (hk : (WreathAction.slots f).support K ⊆ I) (h : M.Passes f I K) :
    ∀ g, M.q g ∈ K → M.act g ∈ M.B := by
  obtain ⟨H,hH,hh⟩ := M.killed_modulo base f hf K I hk h
  have hl := M.lift_kernel H hH (fun g hg => hh g hg)
  exact fun _ hg => M.mem_of_kernel (hl hg)

end GI.Position.LiftCover
