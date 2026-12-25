module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Outer

@[expose] public section

/-! # Lift the compressed stabilizer generators to their actual local row images -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay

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

abbrev embed (t : Tag) := t.project.comp t.part.subtype

abbrev inner (t : Tag) (S : Star.Node t.part) : Domain :=
  ⟨t.part,inferInstance,t.k,embed t,t.localGroup,S⟩

abbrev leaf (t : Tag) := inner t t.blank.P.tree.last


theorem child_pairs {H : α → Type} [∀ i, Group (H i)] {b n s m : α → ℕ}
    (R : ∀ i, Numbered (b i) (s i) (H i))
    (ρ : ∀ i, RightAction (H i) (Fin (n i)))
    (σ : ∀ i, RightAction (H i) (Fin (m i))) (a : ∀ i, Fin (m i))
    (u : LabelScheme.Actions Γ R ρ) (v : LabelScheme.Actions Γ R σ)
    (ha : Num Γ (fun i => (a i).val)) :
    Scan.Batch Γ (fun i => (Scope.stabilizer (R i) (σ i) (a i)).base.gens.map
      (fun g => ((R i).action g.val,(ρ i).toPerm g.val))) := by
  let D := fun i => Scope.stabilizer (R i) (σ i) (a i)
  let l := fun i => (D i).base.gens
  have w := First.Direct.Extension.compressed R σ a v.size v.degree ha v.columns
  have left : PermList Γ (fun i => ((l i).map (D i).embed).map (R i).action) := by
    apply Word.congr w
    intro i
    simp only [List.map_map]
    rfl
  apply First.Direct.Extension.paired l (fun i g => (R i).action g.val)
    (fun i g => (ρ i).toPerm g.val) u.size u.degree w
  apply Word.congr (u.transfer _ left)
  intro i
  simp only [List.map_map]
  rfl

variable {t : α → Tag}

theorem inputs (h : TagData Γ t) (s : Screen Γ t) :
    Scan.Batch Γ (fun i => (t i).blank.D.base.gens.map (fun g =>
      ((t i).blank.D.base.action g,embed (t i) ((t i).blank.P.image g)))) := by
  let a := fun i => (t i).blank
  let k := read_outer s
  let R := fun i => (t i).D.base
  let ρ := fun i => (t i).child.action
  have c := k.batch R (fun i => (ρ i).toPerm.rangeRestrict) h.data.coord.size h.columns
  exact child_pairs R ρ (fun i => (a i).σ) (fun i => (a i).a)
    ⟨h.data.coord.size,h.count,h.columns⟩ ⟨h.data.coord.size,k.count,c⟩ k.origin

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
