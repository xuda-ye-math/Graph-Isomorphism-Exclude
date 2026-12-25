module

public import Isomorphism.LogSquared.ClassRAM.Shape
public import GIReduce.LogSquared.Tables.Large

@[expose] public section

/-! # The short-class guarantee survives installation at a tag -/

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

def FitsSite {m V : ℕ} (σ : RightAction G (Fin m)) (v : Star.Site σ B E V) : Prop :=
  B < m → Nat.card v.part.group ≤ E → Shape (Star.partList R σ v.part) v.refinement

theorem install_large (trees : F.LargeTrees ρ B E)
    (j : ℕ) (hj : j < k) (a : (F.tags ρ j).Index) (h : B < F.width ρ a) :
    F.install ρ R main hs hb he hw trees j hj a =
      ⟨F.designated ρ a,F.first ρ a,F.designated_transitive ρ a,trees j hj a h,
        F.tagged_index ρ a main hs (lt_of_le_of_lt hb h) hw⟩ := by
  unfold Star.Flags.Parts.install
  rw [dite_eq_right (lt_of_le_of_lt hb h).ne']
  rw [dite_eq_right (Nat.not_le_of_gt h)]

theorem fits_install (trees : F.LargeTrees ρ B E)
    (u : ∀ j, ∀ hj : j < k, ∀ a : (F.tags ρ j).Index, ∀ h : B < F.width ρ a,
      Nat.card (F.designated ρ a).group ≤ E →
        Shape (F.groupList ρ R a) (trees j hj a h))
    (j : ℕ) (hj : j < k) (a : (F.tags ρ j).Index) :
    FitsSite (Scope.stabilizer R (F.tags ρ j).tableAction a).base (F.localAction ρ a)
      (F.install ρ R main hs hb he hw trees j hj a) := by
  intro h
  rw [install_large F ρ R main hs hb he hw trees j hj a h]
  exact u j hj a h

end GI.LogSquared.Wide.Wire.ClassPlay
end
