module

public import Isomorphism.LogSquared.LocalRAM.ChiefRepresentatives

@[expose] public section

/-! # Computing the ordered transversal without a quotient oracle -/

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

include hn hb in
theorem comparison :
    let _ : ∀ i, DecidablePred (· ∈ (B i).group) := fun i => membership (v i).D (B i)
    First.Affine.Chart.Seed.Matches Γ (fun i => Transversal.right (B i).group) (fun _ => 1) (fun i => (v i).act) := by
  intro inst β Δ e r hr g t h₁ h₂
  have hd := hn.pull e r hr
  have hl : Given Δ (fun i => v (e i)) (fun i => B (e i)) := Word.pull hb e r hr
  apply (hl.member (h₁.mul (h₂.inv hd) hd) hd).congr
  intro i
  exact congrArg bit (propext (same (v (e i)) (B (e i)) (g i) (t i)))

variable [∀ i, Finite (v i).G]

include hn hb hu in
theorem roster {c : α → ℕ} (hc : Num Γ c)
    (h : ∀ i, (B i).group ≤ (U i).group)
    (hw : ∀ i, BuildChain.width (v i).D (B i) (U i) ≤ c i) :
    PermList Γ (fun i => (representatives (v i).D (B i) (U i) (h i)).reps.map (v i).act) := by
  let _ : ∀ i, DecidablePred (· ∈ (B i).group) := fun i => membership (v i).D (B i)
  have p := First.Affine.Chart.Seed.limited_word (fun i => Transversal.right (B i).group)
    (fun _ => 1) (fun i => (v i).act) (fun i => (U i).gens)
    hn hc hc hu (comparison v B hn hb)
  apply Word.congr p
  intro i
  exact congrArg (fun l => (Codec.permutation (v i).n).list.put (l.map (v i).act))
    (reps (v i) (B i) (U i) (h i) (c i) (hw i))

end Refinement

end GI.LogSquared.Wide.Wire.TablesRun
end
