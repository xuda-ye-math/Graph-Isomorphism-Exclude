module

public import Isomorphism.LogSquared.ClassRAM.Sites

@[expose] public section

/-! # Shape of the tree for every local factor within the order cap -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open Star.Flags.Parts

variable {G L : Type} [Group G] [Group L] {n k s b B E w d : ℕ}
    {τ : RightAction G (Fin k)} (F : Star.Flags.Parts τ) (ρ : RightAction G (Fin n))
    (R : Numbered b s G) (main : GI.CFSG) (hs : F.Genuine ρ)
    (hb : 1 ≤ B) (he : n ≤ E) (hw : CFSG.Scale.outerPower+1 ≤ w)

variable {μ : G →* L} (hg : GammaHat d L) (hf : μ.ker ≤ τ.toPerm.ker)
    (hr : μ.ker ≤ ρ.toPerm.ker) (hc : d^Models.orderPower ≤ B)
    (more : F.Remaining ρ R B E)

theorem fits_tree (j : ℕ) (hj : j < k) (a : (F.tags ρ j).Index) (h : B < F.width ρ a)
    (small : Nat.card (F.designated ρ a).group ≤ E) :
    Shape (F.groupList ρ R a)
      (F.makeTrees ρ R hg main hf hr hb hc hs more j hj a h) := by
  have hn := lt_of_le_of_lt hb h
  have h₁ := (F.kind ρ a hs hn).1
  have h₂ := (F.kind ρ a hs hn).2.1
  exact dispatched (F.groupList ρ R a) _ (F.first ρ a) main (F.kind ρ a hs hn).2.2
    (F.embeds ρ a hs hg hf hr hn) hc (F.designated_transitive ρ a) h (more j hj a h) small

theorem fits_made (j : ℕ) (hj : j < k) (a : (F.tags ρ j).Index) :
    FitsSite (Scope.stabilizer R (F.tags ρ j).tableAction a).base (F.localAction ρ a)
      (F.install ρ R main hs hb he hw
        (F.makeTrees ρ R hg main hf hr hb hc hs more) j hj a) :=
  fits_install F ρ R main hs hb he hw _ (fits_tree F ρ R main hs hb hg hf hr hc more) j hj a

end GI.LogSquared.Wide.Wire.ClassPlay
end
