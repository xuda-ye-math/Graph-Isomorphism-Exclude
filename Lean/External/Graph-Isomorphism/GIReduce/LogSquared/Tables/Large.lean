module

public import GIReduce.LogSquared.Tables.Dispatch

@[expose] public section

/-!
# The remaining classical refinement problem

Only a fiber wider than the polynomial cutoff whose simple group
order exceeds the whole leaf allowance requires a further construction.
The selected model is provided by a verified scan of the actual image.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

variable {μ : G →* L} {s d b B E w : ℕ} (R : Numbered b s G)
    (hg : GammaHat d L) (main : CFSG) (h : F.Copies ρ T) (ha : ¬ Simple.NaturalAlternating T)
    (hf : μ.ker ≤ τ.toPerm.ker) (hr : μ.ker ≤ ρ.toPerm.ker)
    (hb : 1 ≤ B) (hc : d^GI.LogSquared.Models.orderPower ≤ B)

def groupList (a : (F.tags ρ j).Index) : Listing (F.designated ρ a).group :=
  partList (Scope.stabilizer R (F.tags ρ j).tableAction a).base _ (F.designated ρ a)

abbrev Remaining (B E : ℕ) :=
  ∀ j, j < k → ∀ a : (F.tags ρ j).Index, B < F.width ρ a →
    E < Nat.card (F.designated ρ a).group → Found (F.groupList ρ R a) → F.tree ρ a B E

def makeTrees (hs : F.Genuine ρ) (more : F.Remaining ρ R B E) : F.LargeTrees ρ B E := by
  intro j hj a hwide
  have hn := lt_of_le_of_lt hb hwide
  have hs₁ := (F.kind ρ a hs hn).1
  have hs₂ := (F.kind ρ a hs hn).2.1
  exact dispatch (F.groupList ρ R a) _ (F.first ρ a) main (F.kind ρ a hs hn).2.2
    (F.embeds ρ a hs hg hf hr hn) hc (F.designated_transitive ρ a) hwide
    (more j hj a hwide)

include h ha in
omit [Finite T] in
theorem factor_order (a : (F.tags ρ j).Index) (hn : 1 < F.width ρ a) :
    Nat.card (F.designated ρ a).group = Nat.card T := by
  obtain ⟨e⟩ := F.equivalent ρ a (F.genuine ρ h ha) hn
  obtain ⟨u⟩ := h.same (slot (F.mark ρ a))
  exact Nat.card_congr (u.trans e).symm.toEquiv

def bounded (small : n ≤ B ∨ Nat.card T ≤ E) : F.Remaining ρ R B E := by
  intro j _ a hwide hbig _
  apply False.elim
  rcases small with he | he
  · exact hwide.not_ge ((F.width_le ρ a).trans he)
  rw [F.factor_order ρ h ha a (lt_of_le_of_lt hb hwide)] at hbig
  exact hbig.not_ge he

end Parts
end Flags
end GI.LogSquared.Star
