module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Ratio

@[expose] public section

/-!
# Scalar action inside a projective transporter

Moving the target back by the projective representative puts it on
the source line. Every source subgroup element acts by a multiplier.
The selected pivot computes that multiplier on the original cover.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    {C : Chart N} {i : Fin C.count} {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {A : C.Action i F V}

structure Hit (A : C.Action i F V) (v w : V) where
  coset : GeneratorCoset (C.labels.stabilizer i)
  exact : coset.solutions = A.lines v w
  nonzero : v ≠ 0

namespace Hit

variable {v w : V} (z : A.Hit v w)

abbrev S := listGroup z.coset.generators

def target := A.ρ.act z.coset.rep⁻¹ w

theorem scaled (g : z.S) : ∃ c : Fˣ, (c : F) • A.ρ.act g.val v = z.target := by
  have hg : g.val*z.coset.rep ∈ A.lines v w :=
    z.exact.le ((mul_mem_rightSet _ _ _).mpr g.property)
  obtain ⟨c,hc⟩ := hg
  refine ⟨c,?_⟩
  have he := congrArg (A.ρ.act z.coset.rep⁻¹) hc
  rw [map_smul,← A.ρ.act_mul,mul_inv_cancel_right] at he
  exact he

theorem target_on_line : ∃ c : F, z.target = c • v := by
  obtain ⟨c,hc⟩ := z.scaled 1
  rw [Subgroup.coe_one,A.ρ.act_one] at hc
  exact ⟨c,hc.symm⟩

theorem on_line (g : z.S) : ∃ c : F, A.ρ.act g.val v = c • v := by
  obtain ⟨c,hc⟩ := z.scaled g
  obtain ⟨b,hb⟩ := z.target_on_line
  refine ⟨(↑c⁻¹ : F)*b,?_⟩
  rw [mul_smul,← hb,← hc,← mul_smul,Units.inv_mul,one_smul]

variable [DecidableEq F] (e : Basis (Fin n) F V)

def multiplier (g : z.S) := ratio e v (A.ρ.act g.val v)

theorem action (g : z.S) : A.ρ.act g.val v = z.multiplier e g • v := by
  obtain ⟨c,hc⟩ := z.on_line g
  rw [multiplier,hc,ratio_smul e _ z.nonzero]

theorem target_eq : z.target = ratio e v z.target • v := by
  obtain ⟨c,hc⟩ := z.target_on_line
  rw [hc,ratio_smul e _ z.nonzero]

theorem one : z.multiplier e 1 = 1 := by
  rw [multiplier,Subgroup.coe_one,A.ρ.act_one]
  exact (congrArg (ratio e v) (one_smul F v).symm).trans (ratio_smul e _ z.nonzero 1)

theorem mul (g k : z.S) : z.multiplier e (g*k) = z.multiplier e g * z.multiplier e k := by
  change ratio e v (A.ρ.act (g.val*k.val) v) = _
  rw [A.ρ.act_mul,z.action e g,map_smul,z.action e k,← mul_smul,ratio_smul e _ z.nonzero]

end Hit
end GI.Vector.Affine.Frame.Coordinate.Chart.Action
