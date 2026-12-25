module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.PairColumns

@[expose] public section

/-!
# The ordinary diagonal test and filtering on the square

Append the two independently varying residual lists to both sides.
The ordinary return is filtered back into the original matched coset.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height

namespace Pairing

variable (t : Pairing)

abbrev ambient := GI.Faithful.Paired.diagonalCoset t.x.B
abbrev diagonal (p : t.Pair) := Split.diagonal t.x.C.residual t.x.B p
abbrev filter (p : t.Pair) (b : Option t.Pair) :=
  Split.recover t.x.C.residual p t.x.H.subtype t.x.H.subtype_injective b

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {t : α → Pairing} (h : Input Γ t)

include h

theorem ambientRows :
    PermList Γ (fun i => (t i).ambient.generators.map (t i).square) := by
  let u := fun i => (t i).x.H.subtype
  have sync := Diagonal.synchronized u h.chart.data.degree (fun i => (t i).x.B)
    (fun _ => id) (fun _ => id) h.chart.cover h.chart.cover
  apply Word.congr sync
  intro i
  dsimp only [Pairing.ambient,GI.Faithful.Paired.diagonalCoset]
  rw [List.map_map]
  rfl

theorem ambient : Word Γ (fun i => coset (t i).square (t i).ambient) := by
  apply (Word.append h.ambientRows (Scan.Table.identity h.degree)).congr
  intro i
  change _ = (Codec.permutation _).list.put ((t i).ambient.generators.map (t i).square) ++
    (Codec.permutation _).put ((t i).square 1)
  rw [map_one]

variable (p : ∀ i, (t i).Pair)

theorem diagonalLeft :
    Word Γ (fun i => coset (t i).square ((t i).diagonal (p i)).left) :=
  Replies.saturate (fun i => (t i).square) h.degree
    (fun i => productGenerators (t i).x.C.residual (t i).x.C.residual)
    (fun i => (t i).ambient) h.independent h.ambient

variable (hp : Word Γ (fun i => coset (t i).square (p i)))

include hp

theorem diagonalRight :
    Word Γ (fun i => coset (t i).square ((t i).diagonal (p i)).right) :=
  Replies.saturate (fun i => (t i).square) h.degree
    (fun i => productGenerators (t i).x.C.residual (t i).x.C.residual)
    p h.independent hp

theorem filter (b : ∀ i, Option (t i).Pair)
    (hb : Word Γ (fun i => reply (t i).square (b i))) :
    Word Γ (fun i => reply (t i).square ((t i).filter (p i) (b i))) :=
  Replies.filter (fun i => (t i).square)
    (fun i => Wreath.square_injective _ (t i).x.H.subtype_injective) h.degree
    (fun i => productGenerators (t i).x.C.residual (t i).x.C.residual)
    p h.independent hp b hb

end Input

end Pairing

end GI.Quartic.Large.Linear.Jobs.AttachRAM
