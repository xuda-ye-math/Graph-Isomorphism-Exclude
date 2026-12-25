module

public import GIReduce.Bound.Inflation.Wreath
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# Numbering all simple factors at the original parameter

The source of the chief section may have a large permutation degree.
Only its quotient contributes to the composition bound. Each simple
factor embeds in the original symmetric group, so it can always be
numbered within the quadratic scale. No recognition of alternating
factors and no increase of the composition parameter are needed.
-/

namespace GI.Quartic.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple

variable {d : ℕ}

section
variable {J : TopBase d} {C V : Slice J} (w : PerfectStep C V) (v : w.context.Seed)

theorem seed_order : v.order ≤ requestScale d := by
  obtain ⟨f,hf⟩ := w.embeds_seed v
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_perm,Nat.card_fin] at h
  rw [v.exact_order]
  exact h.trans (factorial_le_request d)

theorem threshold :
    v.order ≤ (Scales.mk d).P ^ sparseExponent (d^2) 0 := by
  refine (seed_order w v).trans ?_
  exact (Nat.pow_le_pow_left (Scales.mk d).two_le_P _).trans
    (Nat.pow_le_pow_right (Scales.mk d).P_pos (by unfold sparseExponent; omega))

def action : w.Action (d^2) := w.numbered w.context.seed (threshold w _)

theorem action_degree (he : J.cyclicLifts = []) :
    (action w).n ≤ J.logIndex * requestScale d :=
  Nat.mul_le_mul (w.count_le w.context.seed.split he) (seed_order w w.context.seed)

end

variable (t : TopQuestion d) {B U : Slice t.J} (w : PerfectStep B U)

def number : Numbered d (t.q + t.q * (action w).n) (Inflated.Target t (action w)) :=
  { Inflated.number t (action w) 0 with
    classBound := by
      have h : GammaHat d B.cover.denote := (B.enlarge w.above).classBound
      exact Wreath.gammaHat
        (GammaHat.of_surjective _ (action w).act.rangeRestrict_surjective h)
        (by simpa using t.short) }

theorem generators_length : (number t w).gens.length ≤ t.measure^3 :=
  Inflated.generators_length t (action w) 0

def request (z : GeneratorCoset (t.Source × t.Source)) : Input d :=
  Inflated.test (number t w) (Inflated.image t (action w)) z

end GI.Quartic.Inflation
