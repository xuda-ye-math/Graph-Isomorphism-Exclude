module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Recognized
public import Isomorphism.LogSquared.ClassRAM.Sites

@[expose] public section

/-! # The scan certificate survives installation at each large site -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open Star.Flags.Parts

variable {G L : Type} [Group G] [Group L] {n k s b B E w d e : ℕ}
    {τ : RightAction G (Fin k)} (F : Star.Flags.Parts τ) (ρ : RightAction G (Fin n))
    (R : Numbered b s G) (main : GI.CFSG)

def LargeSite {m V : ℕ} (σ : RightAction G (Fin m)) (v : Star.Site σ B E V) : Prop :=
  B < m → E < Nat.card v.part.group →
    Chosen (Star.partList R σ v.part) (Star.onRows σ v.part) v.point v.refinement 40008

theorem installed (hs : F.Genuine ρ)
    (hb : 1 ≤ B) (he : n ≤ E) (hw : CFSG.Scale.outerPower+1 ≤ w)
    (trees : F.LargeTrees ρ B E)
    (u : ∀ j, ∀ hj : j < k, ∀ a : (F.tags ρ j).Index, ∀ h : B < F.width ρ a,
      E < Nat.card (F.designated ρ a).group →
        Chosen (F.groupList ρ R a) _ (F.first ρ a) (trees j hj a h) 40008)
    (j : ℕ) (hj : j < k) (a : (F.tags ρ j).Index) :
    LargeSite (Scope.stabilizer R (F.tags ρ j).tableAction a).base (F.localAction ρ a)
      (F.install ρ R main hs hb he hw trees j hj a) := by
  intro h
  rw [ClassPlay.install_large F ρ R main hs hb he hw trees j hj a h]
  exact u j hj a h

variable {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    {μ : G →* L} {I : Star.Interface d} (hg : Star.Port I ((d+2)^e) μ)
    (hc : F.Copies ρ T) (ha : ¬ GI.Simple.NaturalAlternating T)
    (hf : μ.ker ≤ τ.toPerm.ker) (hr : μ.ker ≤ ρ.toPerm.ker)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ e)

set_option exponentiation.threshold 40008 in
theorem make (j : ℕ) (hj : j < k) (a : (F.tags ρ j).Index)
    (h : (d+2)^e < F.width ρ a) (big : (n+2)^40008 < Nat.card (F.designated ρ a).group) :
    Chosen (F.groupList ρ R a) _ (F.first ρ a)
      (F.makeTrees ρ R hg.classBound main hf hr (Nat.one_le_pow _ _ (Nat.succ_pos _))
        (degree_power d ((le_max_left _ _).trans he)) (F.genuine ρ hc ha)
        (F.catalogueTrees ρ R hg hc ha hf hr he (le_refl 40008)) j hj a h) 40008 := by
  have hn := lt_of_le_of_lt (Nat.one_le_pow _ _ (Nat.succ_pos _)) h
  have hs := F.genuine ρ hc ha
  have h₁ := (F.kind ρ a hs hn).1
  have h₂ := (F.kind ρ a hs hn).2.1
  have hd := F.embeds ρ a hs hg.classBound hf hr hn
  refine dispatched (F.groupList ρ R a) _ (F.first ρ a) main (F.kind ρ a hs hn).2.2 hd
    (degree_power d ((le_max_left _ _).trans he)) (F.designated_transitive ρ a)
    h _ big ?_
  intro x hx
  exact verified_choice _ _ _ x hx hd (degree_power d ((le_max_right _ _).trans he))
    h (le_refl _) (Nat.pow_le_pow_left ((F.width_le ρ a).trans (Nat.le_add_right n 2)) _)

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
