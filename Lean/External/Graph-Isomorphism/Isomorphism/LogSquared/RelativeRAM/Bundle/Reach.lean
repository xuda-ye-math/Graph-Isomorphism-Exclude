module

public import Isomorphism.First.Enumeration.Mixed.Selection.Lists
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Distinct
public import Isomorphism.LogSquared.RelativeRAM.Coset.Installed

@[expose] public section

/-! # Orbit equivalence from paired columns and a list of subgroup generators -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeBundlePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.Flags

open GI.RAM.First.Affine.Chart
variable {G : α → Type} [∀ i, Group (G i)] {n d s : α → ℕ}
    {R : ∀ i, Numbered (d i) (s i) (G i)}
    {ρ : ∀ i, RightAction (G i) (Fin (n i))}

theorem reachable (a : LabelScheme.Actions Γ R ρ)
    (l : ∀ i, List (G i)) (hl : PermList Γ (fun i => (l i).map (R i).action))
    (x y : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => bit (∃ g ∈ listGroup (l i), (ρ i).act (x i) g = y i)) := by
  let v := fun i => Sift.orbitReps (ρ i) (x i) (l i)
  let m := fun i => (v i).length
  have size : Num Γ (fun i => Fintype.card (Fin (n i))) :=
    a.degree.congr (fun i => (Fintype.card_fin _).symm)
  have w : PermList Γ (fun i => (v i).map (R i).action) :=
    Seed.stages ρ x (fun i => (R i).action) l a.size size hl
      (fun _ => Sift.orbitReps_length _ _ _) (a.point x hx)
  have t := Atom.Probe.entries (l := v) (f := fun i => ⇑(R i).action) w a.size
  have b := a.pull (Δ := Γ.bindFin m) Sigma.fst some (fun _ _ => rfl)
  have z := b.move (fun i => (v i.1).get i.2) t (fun i => x i.1) (hx.liftFin m)
  have eq := First.Direct.Mask.equal (Γ := Γ.bindFin m) (x := fun i => (ρ i.1).act (x i.1) ((v i.1).get i.2))
    (y := fun i => y i.1) z (hy.liftFin m)
  have hw := every (l := v) (p := fun i g => ¬ (ρ i).act (x i) g = y i)
    (w.count.congr fun _ => List.length_map _) (bit_not eq)
  apply (bit_not hw).congr
  intro i
  apply congrArg bit
  apply propext
  push Not
  constructor
  · rintro ⟨r,hr,e⟩
    exact ⟨r,Sift.orbitReps_inside _ _ _ _ hr,e⟩
  rintro ⟨g,hg,e⟩
  obtain ⟨r,hr,he⟩ := Sift.orbitReps_complete (ρ i) (x i) (l i) hg
  exact ⟨r,hr,he.trans e⟩

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
