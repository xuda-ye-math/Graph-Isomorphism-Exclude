module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Transport
public import Isomorphism.LogSquared.LocalRAM.TableOrigin

@[expose] public section

/-! # Relabelling the induced column list by the compressed scope generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.Graph.FirstPlans.Frame.Layers (rowInput legend parentData header packet rows_eq parent_header)
variable {α : Type} {Γ : Formula.Context α} {x : α → Atlas} {z : ∀ i, (x i).Task}
    {b : ∀ i, (x i).Board (z i)}

variable {main : GI.CFSG} {r : Rates}

open GI.RAM.ShortRead

theorem strip_header {s k : α → ℕ} {p : ∀ i, List (Perm (s i) × Perm (k i))}
    (hs : Num Γ s) (hk : Num Γ k) (h : Word Γ (fun i => First.Request.header (p i))) :
    Scan.Batch Γ p := by
  apply ((h.drop hs.put.length).drop hk.put.length).congr
  intro i
  simp only [First.Request.header,List.drop_left]
  rfl

theorem action_on {G : α → Type} [∀ i, Group (G i)] {d s k : α → ℕ}
    (R : ∀ i, Numbered (d i) (s i) (G i)) (ρ : ∀ i, RightAction (G i) (Fin (k i)))
    (l : ∀ i, List (G i)) (hs : Num Γ s) (hk : Num Γ k)
    (h : Scan.Batch Γ (fun i => (R i).gens.map ((R i).action.prod (ρ i).toPerm)))
    (hl : PermList Γ (fun i => (l i).map (R i).action)) :
    Scan.Batch Γ (fun i => (l i).map ((R i).action.prod (ρ i).toPerm)) := by
  have g : PermList Γ (fun i => (R i).gens.map (R i).action) := by
    apply Word.congr (First.Direct.Extension.left hs hk h)
    intro i
    simp only [List.map_map]
    rfl
  have t : PermList Γ (fun i => (R i).gens.map (ρ i).toPerm) := by
    apply Word.congr (First.Direct.Extension.right hs hk h)
    intro i
    simp only [List.map_map]
    rfl
  have q := Atom.Lift.transfer (fun i => (R i).action) (fun i => (ρ i).toPerm)
    (fun i => (R i).injective) (fun i => (R i).gens) l (fun i => (R i).generated)
    hs hk g t hl
  exact First.Direct.Extension.paired l (fun i => (R i).action) (fun i => (ρ i).toPerm)
    hs hk hl q

end GI.LogSquared.Wide.Wire.TablesRun
end
