module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectLarge
public import GIReduce.LogSquared.Positions.TreeDualDetectIndex

@[expose] public section

/-! # Enumerating all rows that generate large components -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open DualAxis.Detect

def Space.accepted (q : Space) (b : ℕ) : CoverTable (Accepted b q.G) :=
  Subtable.table Subtype.val q.labels Subtype.val_injective

variable {b : α → ℕ}

theorem Paired.accepted (d : Paired Γ f) (hb : Num Γ b) :
    Subtable.Read Γ (fun i => @Subtype.val (a i).G (fun x => Large (b i) (Detect.twice x)))
      (fun i => (a i).labels) (fun _ => Subtype.val_injective) := by
  apply Subtable.read _ _ d.order
  let n := fun i => (a i).order
  apply ((d.lift n).accept (hb.liftFin n)
    (g := fun z => (a z.1).labels.rows.get z.2) (numbered _)).congr
  intro z
  apply congrArg bit
  exact propext ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨y,e⟩; rw [← e]; exact y.property⟩

def Space.generators (q : Space) (b : ℕ) :=
  (q.accepted b).rows.map Subtype.val

theorem Paired.acceptedGens (d : Paired Γ f) (hb : Num Γ b) :
    PermList Γ (fun i => ((a i).generators (b i)).map (a i).display.act) := by
  let l := fun i => (a i).accepted (b i)
  let n := fun i => (l i).rows.length
  have h := ((d.lift n).accepted (hb.liftFin n)).rank
    (fun z => (l z.1).rows.get z.2) (numbered _)
  have e := (d.toRead.lift n).regularTable (g := fun z : Σ i, Fin (n i) => ((l z.1).rows.get z.2).val) h
  let g := fun i => ⇑(a i).display.act ∘ (@Subtype.val (a i).G (fun x => Large (b i) (Detect.twice x)))
  apply Word.congr (Atom.Probe.mapTables (l := fun i => (l i).rows)
    g (d.accepted hb).count e)
  exact fun i => congrArg (Codec.permutation _).list.put List.map_map.symm
end Local

end Node

end GI.LogSquared.FrameRAM
end
