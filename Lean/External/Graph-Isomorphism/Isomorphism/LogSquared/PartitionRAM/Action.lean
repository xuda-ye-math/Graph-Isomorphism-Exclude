module

public import Isomorphism.LogSquared.PartitionRAM.Promote
public import Isomorphism.First.Quartic.Ordinary.RowSource.First
public import Isomorphism.LogSquared.WideRAM.Common

@[expose] public section

/-! # Read the top action from the owner key and the ordered generator images -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.PartitionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide

open GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
open GI.Service

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ} {x : ∀ i, Faithful.Input (d i)}

variable {t : ∀ i, Terminal (x i) cutMonomial}

theorem onCells (hn : Num Γ (fun i => (x i).degree))
    (hk : Word Γ (fun i => Promotion.key (t i).cell))
    (g : ∀ i, (t i).extended) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Scan.Table Γ (fun i => (t i).topMap (g i)) := by
  let m := fun i => (t i).m
  have hm : Num Γ m := slots hk
  apply Scan.table hm
  obtain ⟨v,hv,he⟩ := preimage (Γ := Γ.bindFin m)
    (o := fun z => (t z.1).cell) (hk.liftFin m) (hn.liftFin m)
    (fun z => (t z.1).onto) Sigma.snd (Num.finIndex Γ m)
  apply (owner (Γ := Γ.bindFin m) (o := fun z => (t z.1).cell) (hk.liftFin m)
    (fun z => (g z.1).val (v z)) ((hg.liftFin m).apply (j := v) hv)).congr
  intro z
  exact congrArg Fin.val (((t z.1).topMap_apply (g z.1) (v z)).symm.trans
    (congrArg (⇑((t z.1).topMap (g z.1))) (he z)))

open GI.Quartic.OrdinaryRAM.Regular.Layers (TopData)

theorem topData (hn : Num Γ (fun i => (x i).degree))
    (hk : Word Γ (fun i => Promotion.key (t i).cell))
    (hg : PermList Γ (fun i => (t i).promote.cover.generators.map (t i).extended.subtype)) :
    TopData Γ (fun i => (t i).frame) := by
  let s := fun i => (t i).promote.cover.generators
  let k := fun i => (s i).length
  have r := Atom.Probe.entries (l := s) (f := fun i => (t i).extended.subtype) hg hn
  refine ⟨slots hk,Atom.Probe.mapTables (l := s) (fun i => (t i).topMap)
    (hg.count.congr fun _ => List.length_map _) ?_⟩
  exact onCells (Γ := Γ.bindFin k) (x := fun z => x z.1) (t := fun z => t z.1)
    (hn.liftFin k) (hk.liftFin k) (fun z => (s z.1).get z.2) r

end GI.LogSquared.PartitionRAM
end
