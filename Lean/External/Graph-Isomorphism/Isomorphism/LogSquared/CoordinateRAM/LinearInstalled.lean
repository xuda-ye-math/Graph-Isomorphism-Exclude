module

public import Isomorphism.LogSquared.CoordinateRAM.TrialSource

@[expose] public section

/-! # Pay for the special linear family directly from the original chief survey -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.Inflation.Affine
open ModelPlay

theorem linearStart : LinearStart := by
  intro α Γ y h a ha f tag
  let C := fun i => (y i).D
  let main := fun i => (y i).main
  let c := fun i => (y i).covers
  let B := fun i => Format.ofTrial (chosenAnswer (C i) (a i) (f i)).1
  let _ : ∀ i, Fintype (B i).K := fun i => Recognized.fieldList (B i)
  let _ : ∀ i, Algebra (ZMod (B i).p) (B i).K := fun i => Recognized.scalars (B i)
  let l := fun i => Recognized.constant (B i)
  have src := fun i => trialSource (y i) (a i) (f i) (tag i)
  dsimp only [Recognized.Seed] at src
  choose n size hn e he using src
  have v : Space Γ B (fun i => n i+2) := by
    rw [funext size]
    exact trialSpace h a ha f
  have plain := fun i => ((refine_iff (C i) (a i)).mp (f i)).1
  rw [funext he]
  intro β Δ j u k hk
  exact specialSeed (B := B) (n := n) (layers h) a ha main h.scale plain c hn v e
    l (fun i => Recognized.constant_base (B i)) j u k hk

theorem linearFamily : FamilyRead false false := linearFromSeed linearStart

theorem recover_polar (symplectic : FamilyRead false true)
    (unitary : FamilyRead true false) (quadratic : FamilyRead true true) (fixed : FixedVisible) :
    Renders := recover_families linearFamily symplectic unitary quadratic fixed

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
