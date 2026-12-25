module

public import Isomorphism.LogSquared.RelativeRAM.Series.Numbering

@[expose] public section

/-! # The induced action on the parent classes for either kind of section -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

variable {x : α → Fiber} {v : ∀ i, Row (x i)}

namespace Seen
variable (h : Seen Γ v)
include h

theorem element (g : ∀ i, (x i).H)
    (hg : Scan.Table Γ (fun i => (x i).D.base.action (g i)))
    (j : ∀ i, Fin (v i).p.count) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((v i).p.action.toPerm (g i) (j i)).val) := by
  have curr := (h.image g hg).apply (j := fun i => (v i).p.child (j i)) (h.least j hj)
  apply (h.parent (fun i => (v i).ρ.toPerm (g i) ((v i).p.child (j i))) curr).congr
  intro i
  rw [RightAction.toPerm_apply,(v i).p.layer.respects,(v i).p.child_parent]
  rfl

theorem liftFin (n : α → ℕ) :
    Seen (Γ.bindFin n) (fun j => v j.1) :=
  h.pull ⟨some,fun _ _ => rfl⟩

theorem permutation (g : ∀ i, (x i).H)
    (hg : Scan.Table Γ (fun i => (x i).D.base.action (g i))) :
    Scan.Table Γ (fun i => (v i).p.action.toPerm (g i)) :=
  let m := fun i => (v i).p.count
  Scan.table h.parents ((h.liftFin m).element (fun z => g z.1)
    (hg.liftFin m) Sigma.snd (Num.finIndex Γ m))

theorem induced : Scan.Batch Γ (fun i => (x i).D.base.gens.map
    ((x i).D.base.action.prod (v i).p.action.toPerm)) := by
  let l := fun i => (x i).D.base.gens
  let m := fun i => (l i).length
  have g := Atom.Probe.entries (l := l) (f := fun i => (x i).D.base.action)
    h.scope.gens h.scope.degree
  have hm : Num Γ m := h.scope.gens.count.congr fun _ => List.length_map _
  have tab := Atom.Probe.mapTables (l := l) (fun i => (v i).p.action.toPerm)
    hm ((h.liftFin m).permutation (fun z => (l z.1).get z.2) g)
  exact First.Direct.Extension.paired l (fun i => (x i).D.base.action)
    (fun i => (v i).p.action.toPerm) h.scope.degree h.parents h.scope.gens tab

end Seen

variable {x : α → Fiber} {v : ∀ i, Section (x i)}

namespace Read
variable (h : Read Γ v)
include h

theorem parents : Num Γ (fun i => (v i).p.count) := h.seen.parents

theorem induced : Scan.Batch Γ (fun i => (x i).D.base.gens.map
    ((x i).D.base.action.prod (v i).p.action.toPerm)) := h.seen.induced

end Read

end GI.LogSquared.Wide.Wire.RelativeCascade
end
