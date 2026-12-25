module

public import Isomorphism.LogSquared.FrameRAM.PacketWord

@[expose] public section

/-! # Store all operators on the prime basis once -/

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
open GI.RAM.Auxiliary.SingleExponential GI.Position.Batches
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic.Aligned.Common
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Packet
open BasisRAM
open GI.RAM.Auxiliary.SingleExponential.Double
variable {a : α → Node}

variable (h : Data Γ a)
include h

theorem storeCoeff (j : ∀ i, Fin (a i).B.m) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => basisAction (a i) (j i)) := by
  let n := fun i => (a i).B.n * (a i).B.e
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply h.target.collect _ (fun i => (a i).coefficient (j i))
  exact h.applyCoeff inc (fun z => j z.1) (fun z => (a z.1).native z.2)
    (hj.liftFin n) ((h.target.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

theorem save (alg : Nonunit.Visible Γ (fun i => (a i).scalarBasis)) :
    Word Γ (fun i => word (a i)) := by
  let m := fun i => (a i).B.m
  let n := fun i => (a i).seeds.length
  have j : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hj := Atom.Probe.entries (l := fun i => (a i).seeds) (f := fun i => (a i).act)
    h.seeds h.degree
  refine Read.pack ⟨h.field.size,h.n,h.left,h.right,h.field.table_word,alg.table_word,
    series_word h.m ?_,h.seeds,series_word (h.seeds.count.congr (fun _ => List.length_map _)) ?_⟩
  · exact storeCoeff (h.pull (Δ := Γ.bindFin m) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩)
      Sigma.snd (Num.finIndex Γ m)
  exact (h.pull j).forward (fun z => (a z.1).seeds.get z.2) hj
end Packet

end Node

end GI.LogSquared.FrameRAM
end
