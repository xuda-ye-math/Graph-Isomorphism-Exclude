module

public import Isomorphism.LogSquared.FrameRAM.StrataArchive
public import Isomorphism.LogSquared.FrameRAM.PacketSave

@[expose] public section

/-! # The exact fields of a replacement header -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Archive
variable {α : Type} {Γ : Formula.Context α} {b : α → Archive}

structure Decoded (Γ : Formula.Context α) (b : α → Archive) : Prop where
  funds : Num Γ (fun i => (b i).N)
  prime : Num Γ (fun i => (b i).shape.p)
  cutoff : Num Γ (fun i => (b i).shape.z.M)
  cap : Num Γ (fun i => 2^(b i).shape.z.M)
  keys : Directory Γ (fun i => (b i).shape.back)
  marks : Word Γ (fun i => Numbered.marks (b i).original (b i).shape.front (b i).letters)
  first : Family Γ (fun i => (b i).activeDeck)
  last : ListRead Γ (fun i => (b i).inventory.pool)
  task : Packet.Read Γ (fun i => (b i).original)

theorem Decoded.save (h : Decoded Γ b) : Word Γ (fun i => (b i).chart) :=
  join_word (join_word (join_word h.funds.ones h.prime.ones)
    (join_word h.cutoff.ones h.cap.ones))
    (join_word (join_word (writeKeys h.keys) h.marks)
      (join_word (join_word (saveFamily h.first) (listPack h.last)) h.task.pack))

theorem decode (h : Word Γ (fun i => (b i).chart)) : Decoded Γ b := by
  unfold chart at h
  obtain ⟨params,body⟩ := read_join h
  obtain ⟨addr,thresh⟩ := read_join params
  obtain ⟨n,p⟩ := read_join addr
  obtain ⟨m,c⟩ := read_join thresh
  obtain ⟨layout,rest⟩ := read_join body
  obtain ⟨d,w⟩ := read_join layout
  obtain ⟨decks,job⟩ := read_join rest
  obtain ⟨a,r⟩ := read_join decks
  exact ⟨n,p,m,c,readKeys d,w,readFamily a,listUnpack r,Packet.read job⟩

variable (h : Decoded Γ b)
include h

theorem Decoded.pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Decoded Δ (b ∘ e) := decode (h.save.weaken inc)

theorem Decoded.order : RegularOrder.Read Γ (fun i => (b i).shape.front) := by
  apply Numbered.orderFromMarks h.marks
  apply h.keys.read.degree.congr
  intro i
  exact (Fintype.card_fin _).symm.trans
    ((Fintype.card_congr (RegularOrder.number (b i).shape.front.tail)).trans (Fintype.card_fin _))

end Archive

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
