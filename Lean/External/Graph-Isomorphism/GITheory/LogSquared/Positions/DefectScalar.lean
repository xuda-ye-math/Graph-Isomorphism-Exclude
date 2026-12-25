module

public import GITheory.Algebra.Finite.Projective

@[expose] public section

/-!
# Projectively commuting actions and uniqueness of the scalar discrepancy
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module
namespace Discrepancy
variable {F V D K : Type} [Field F] [AddCommGroup V] [Module F V] [Group D] [Group K]
    (A : ProjectiveRight F D V) (B : ProjectiveRight F K V)

def Rel (d : D) (k : K) (c : Fˣ) : Prop :=
  ∀ x, A.act d (B.act k x) = (c : F) • B.act k (A.act d x)

def Compatible : Prop := ∀ d k, ∃ c, Rel A B d k c

theorem unique [Nontrivial V] {d : D} {k : K} {a b : Fˣ}
    (ha : Rel A B d k a) (hb : Rel A B d k b) : a = b := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have hn : B.act k (A.act d x) ≠ 0 := by
    simpa using hx
  exact Units.ext ((smul_left_inj hn).mp ((ha x).symm.trans (hb x)))

theorem first {g d : D} {k : K} {a b : Fˣ}
    (ha : Rel A B g k a) (hb : Rel A B d k b) :
    Rel A B (g*d) k (a*b) := by
  obtain ⟨c,hc⟩ := A.act_mul g d
  intro x
  rw [hc,hc,ha x,map_smul,hb,map_smul,Units.val_mul]
  simp only [← mul_smul,mul_comm,mul_left_comm]

theorem second {d : D} {k l : K} {a b : Fˣ}
    (ha : Rel A B d k a) (hb : Rel A B d l b) :
    Rel A B d (k*l) (a*b) := by
  obtain ⟨c,hc⟩ := B.act_mul k l
  intro x
  rw [hc,hc,map_smul,hb,ha x,map_smul,Units.val_mul]
  simp only [← mul_smul,mul_comm,mul_left_comm]

end Discrepancy
end GI.LogSquared.Positions
end

