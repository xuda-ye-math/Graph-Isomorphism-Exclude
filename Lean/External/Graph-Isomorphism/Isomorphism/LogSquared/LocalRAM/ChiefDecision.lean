module

public import Isomorphism.LogSquared.LocalRAM.ChiefScan

@[expose] public section

/-! # The perfect-section test controls the enumeration bound -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

namespace Refinement

open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
open GI.RAM.First.Affine.Chart.Seed
open GI.LogSquared.Wide.BuildChain GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (B U : ∀ i, Level (v i))
    (hn : Num Γ (fun i => (v i).n))
    (hg : PermList Γ (fun i => (s i).map (v i).act))
    (hb : Given Γ v B) (hu : Given Γ v U)

variable [∀ i, Finite (v i).G]
    (Z : ∀ i, (B i).Head)

def perfect (i : α) : Prop :=
  (Z i).upper.group ≤ ((B i).derivedOver (v i).D (Z i).upper (s i) (hs i)).group

theorem upper_yes (i : α) (h : perfect v s hs B Z i) :
    (refineHead (v i).D (s i) (hs i) (B i) (Z i)).result.upper = (Z i).upper := by
  unfold refineHead
  dsimp only
  split
  · rfl
  · contradiction

theorem upper_no (i : α) (h : ¬ perfect v s hs B Z i) :
    (refineHead (v i).D (s i) (hs i) (B i) (Z i)).result.upper =
      BuildChain.scan (v i).D (s i) (hs i) (B i)
        (representatives (v i).D (B i) (Z i).upper (Z i).strict.le).reps (Z i).upper := by
  unfold refineHead
  dsimp only
  split
  · contradiction
  · rfl

theorem ceiling (i : α) (h : ¬ perfect v s hs B Z i) :
    BuildChain.width (v i).D (B i) (Z i).upper ≤ abelianOrder (v i).G := by
  apply width_bound _ _ _ (Z i).strict.le
  exact (Z i).kind.resolve_right (fun hp =>
    h (((B i).section_perfect (v i).D (Z i).upper (s i) (hs i)).mpr hp.1))

end Refinement

end GI.LogSquared.Wide.Wire.TablesRun
end
