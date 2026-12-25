module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Ratio

@[expose] public section

/-!
# Multipliers on an arbitrary genuine subgroup after a mixed comparison
-/

namespace GI.LogSquared.Coordinates


noncomputable section
namespace LineCorrection
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module GI.Vector.Affine.Frame.Coordinate

variable {H F V : Type} [Group H] [Field F] [AddCommGroup V] [Module F V]

variable {n : ℕ}

def lines (ρ : LinearRight F H V) (v w : V) : Set H :=
  {g | ∃ c : Fˣ, (c : F) • ρ.act g v = w}

def exactSet (ρ : LinearRight F H V) (v w : V) : Set H := {g | ρ.act g v = w}

theorem subset (ρ : LinearRight F H V) (v w : V) : exactSet ρ v w ⊆ lines ρ v w :=
  fun _ h => ⟨1,by rw [Units.val_one,one_smul]; exact h⟩

variable {ρ : LinearRight F H V}

structure Hit (ρ : LinearRight F H V) (v w : V) where
  coset : GeneratorCoset H
  exact : coset.solutions = lines ρ v w
  nonzero : v ≠ 0

namespace Hit

variable {v w : V} (z : Hit ρ v w)

abbrev S := listGroup z.coset.generators

def target := ρ.act z.coset.rep⁻¹ w

theorem scaled (g : z.S) : ∃ c : Fˣ, (c : F) • ρ.act g.val v = z.target := by
  have hg : g.val*z.coset.rep ∈ lines ρ v w :=
    z.exact.le ((mul_mem_rightSet _ _ _).mpr g.property)
  obtain ⟨c,hc⟩ := hg
  refine ⟨c,?_⟩
  have he := congrArg (ρ.act z.coset.rep⁻¹) hc
  rw [map_smul,← ρ.act_mul,mul_inv_cancel_right] at he
  exact he

theorem target_on_line : ∃ c : F, z.target = c • v := by
  obtain ⟨c,hc⟩ := z.scaled 1
  rw [Subgroup.coe_one,ρ.act_one] at hc
  exact ⟨c,hc.symm⟩

theorem on_line (g : z.S) : ∃ c : F, ρ.act g.val v = c • v := by
  obtain ⟨c,hc⟩ := z.scaled g
  obtain ⟨b,hb⟩ := z.target_on_line
  refine ⟨(↑c⁻¹ : F)*b,?_⟩
  rw [mul_smul,← hb,← hc,← mul_smul,Units.inv_mul,one_smul]

variable [DecidableEq F] (e : Basis (Fin n) F V)

def multiplier (g : z.S) := ratio e v (ρ.act g.val v)

theorem action (g : z.S) : ρ.act g.val v = z.multiplier e g • v := by
  obtain ⟨c,hc⟩ := z.on_line g
  rw [multiplier,hc,ratio_smul e _ z.nonzero]

theorem target_eq : z.target = ratio e v z.target • v := by
  obtain ⟨c,hc⟩ := z.target_on_line
  rw [hc,ratio_smul e _ z.nonzero]

theorem one : z.multiplier e 1 = 1 := by
  rw [multiplier,Subgroup.coe_one,ρ.act_one]
  exact (congrArg (ratio e v) (one_smul F v).symm).trans (ratio_smul e _ z.nonzero 1)

theorem mul (g k : z.S) : z.multiplier e (g*k) = z.multiplier e g * z.multiplier e k := by
  change ratio e v (ρ.act (g.val*k.val) v) = _
  rw [ρ.act_mul,z.action e g,map_smul,z.action e k,← mul_smul,ratio_smul e _ z.nonzero]

end Hit

end LineCorrection
end
end GI.LogSquared.Coordinates

