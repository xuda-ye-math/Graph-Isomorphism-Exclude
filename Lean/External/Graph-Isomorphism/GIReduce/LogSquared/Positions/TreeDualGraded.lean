module

public import GIReduce.LogSquared.Positions.TreeDualReassemble

@[expose] public section

/-!
# Semisimplify any finite representation by induction on dimension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Module Function
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V))

variable {p : ℕ} [Fact p.Prime] [CharP F p] [Finite V]
    {U : Submodule F V} (h : StableSpace σ U)

theorem graded_exists : Nonempty (Graded σ p) := by
  generalize he : finrank F V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hs : ∃ U : Submodule F V, StableSpace σ U ∧ U ≠ ⊥ ∧ U ≠ ⊤
    · obtain ⟨U,hu,hb,ht⟩ := hs
      let _ : Module.Finite F V := Module.Finite.of_finite
      have h₁ : finrank F U < n := by
        have hm := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
        rwa [finrank_top,he] at hm
      have h₂ : finrank F (V ⧸ U) < n := by
        have hm := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hb)
        have hq := U.finrank_quotient_add_finrank
        omega
      obtain ⟨a⟩ := ih _ h₁ (part σ hu) rfl
      let _ : Finite (V ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
      obtain ⟨b⟩ := ih _ h₂ (above σ hu) rfl
      exact ⟨reassemble σ hu a b⟩
    have h₀ : Escapes σ := by
      intro U hu hn
      have hb : U = ⊥ := Classical.byContradiction fun hne => hs ⟨U,hu,hne,hn⟩
      subst U
      exact ⟨⊤,fun _ _ _ => Submodule.mem_top,Ne.symm hn,disjoint_bot_right⟩
    exact ⟨{ W := V, τ := σ, decomposed := h₀, dimension := rfl, factors := le_rfl,
             primary := fun x hx => ⟨0,by simpa using hx⟩ }⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

