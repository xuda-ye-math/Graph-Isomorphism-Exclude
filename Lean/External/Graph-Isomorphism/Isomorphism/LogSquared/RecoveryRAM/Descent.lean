module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Projection
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Run
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Survey
public import Isomorphism.LogSquared.LocalRAM.SweepPort

@[expose] public section

/-! # The actual restriction and all levels of its chief series are readable -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.Vector.Affine.Frame.Chief
open scoped IsMulCommutative

variable {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, GI.Vector.Affine.Job (M i)}
    (h : Affine.Data Γ u x) (v : ∀ i, Affine.Descent.View (M i) (u i))
    (hs : ∀ i, (M i).action.Simple) (hp : ∀ i, 0 < (M i).dimension)
include h v

theorem recorded :
    Affine.Principal.Recorded Γ u (fun i => (descend (M i) (hs i) (hp i)).last) :=
  projection h v hs hp Affine.ChiefScan.refine

theorem series :
    Survey Γ (fun i => (u i).comp (descend (M i) (hs i) (hp i)).last.embed)
      (fun i => (descend (M i) (hs i) (hp i)).series) := by
  have r := recorded h v hs hp
  exact survey r.child (fun i => (v i).child (descend (M i) (hs i) (hp i)).last)
    Affine.ChiefScan.refine (fun i => (descend (M i) (hs i) (hp i)).series)
    (fun i => last_search (hs i) (hp i))

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
