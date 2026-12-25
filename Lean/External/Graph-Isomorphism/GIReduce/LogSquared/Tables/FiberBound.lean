module

public import GIReduce.LogSquared.Tables.FiberSimple

@[expose] public section

/-!
# Charging every tagged fiber to the original rows

Choose one original row per child only for the cardinality proof.
The algorithm uses the first child in the existing enumeration.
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

variable {j : ℕ} (a : (F.tags ρ j).Index)

theorem width_pos : 1 ≤ F.width ρ a := (F.middle ρ j).layer.positive a

def first : Fin (F.width ρ a) := ⟨0,F.width_pos ρ a⟩

theorem width_le : F.width ρ a ≤ n := by
  choose x hx _ using F.child_rep ρ a
  have hi : Function.Injective x := by
    intro b c he
    apply (F.children ρ a).injective
    rw [← hx,← hx,he]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective x hi

variable (main : CFSG) (hs : F.Genuine ρ)

include main hs in
theorem tagged_index (hn : 1 < F.width ρ a) {w : ℕ} (hw : CFSG.Scale.outerPower+1 ≤ w) :
    (F.designated ρ a).group.index ≤ (n+2)^w := by
  obtain ⟨ha,hb,_⟩ := F.kind ρ a hs hn
  have := F.designated_normal ρ a
  have hi := labels_bound (F.localAction ρ a) (F.designated ρ a) (F.first ρ a)
    (F.designated_transitive ρ a) main
  exact hi.trans ((Nat.pow_le_pow_left ((F.width_le ρ a).trans (Nat.le_add_right n 2)) _).trans
    (Nat.pow_le_pow_right (by omega) hw))

variable {μ : G →* L} {d : ℕ} (hg : GammaHat d L)
    (hf : μ.ker ≤ τ.toPerm.ker) (hr : μ.ker ≤ ρ.toPerm.ker)

include hf hr in
theorem local_fixed :
    (μ.comp (F.stabilizer ρ a).subtype).ker ≤ (F.localAction ρ a).toPerm.ker :=
  Row.child_fixed (F.middle ρ j).layer a (F.edge_kernel ρ j μ.ker hf hr)

include hg hf hr hs in
theorem embeds (hn : 1 < F.width ρ a) : EmbedsSym d (F.designated ρ a).group := by
  have := (F.kind ρ a hs hn).1
  exact simple_degree hg _ _ (F.local_fixed ρ a hf hr)

include main hg hf hr hs in
theorem local_order (hn : 1 < F.width ρ a) {w : ℕ} (hw : CFSG.Scale.outerPower+1 ≤ w) :
    Nat.card (F.localAction ρ a).toPerm.range ≤ (n+2)^w * (Scales.mk d).P^imagePower := by
  obtain ⟨ha,hb,hc⟩ := F.kind ρ a hs hn
  rw [← (F.designated ρ a).group.index_mul_card]
  exact Nat.mul_le_mul (F.tagged_index ρ a main hs hn hw)
    (simple_size hg _ _ (F.local_fixed ρ a hf hr) main hc)

end Parts
end Flags
end GI.LogSquared.Star
