module

public import Isomorphism.LogSquared.FrameRAM.CascadeBuild

@[expose] public section

/-! # Discharging traversal from the single-frame obligation -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

variable {r : α → Root} {a : α → Node} {j : ∀ i, Trail (r i).a (a i)} {p : ∀ i, (a i).Model}

def radius (a : Node) (L : Trail.Ledger a) :=
  2 + a.degree + a.p + a.v.d + a.B.m + L.order.length

variable {L : ∀ i, Trail.Ledger (a i)}
theorem radius_num (u : Trail.Base Γ L) : Num Γ (fun i => radius (a i) (L i)) :=
  (((((Num.const Γ 2).add u.entry.degree).add u.entry.field.prime).add
    u.entry.dimension).add u.entry.m).add u.entry.count

theorem firstFits (a : Node) (L : Trail.Ledger a) : Packet.Fits (radius a L) a := by
  unfold radius
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  exact (show a.B.m ≤ radius a L by unfold radius; omega).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)

theorem firstMask (h : Trail.Base Γ L) :
    Trail.Indexed Γ L (fun i => Trail.start (a i)) := by
  refine ⟨h,?_⟩
  intro β Δ e inc y hy
  apply (Num.const Δ 0).congr
  intro i
  have hs : ((L (e i)).order.get (y i)) ∈ Set.range (Trail.start (a (e i))).site :=
    ⟨_,rfl⟩
  simp only [bit,Trail.omitSet,Trail.deleted_iff,ite_eq_right (not_not.mpr hs)]

theorem solve (k : Step) {Q : α → Profile → Prop} (ends : Ends Γ Q)
    (ok : ∀ i, Q i (a i).profile) (u : Trail.Base Γ L)
    (ring : Nonunit.Visible Γ (fun i => (a i).scalarBasis)) (scale : Scale Γ a)
    (funded : Funded Γ a) (pos : ∀ i, 0 < (a i).v.d) : Solved Γ a := by
  let r := fun i => Root.mk (a i) (L i) (radius (a i) (L i)) (Nat.le_add_left _ _) (Q i)
  have w : Visible Γ r := ⟨u,ends.narrow,ends.drop,scale,radius_num u⟩
  obtain ⟨b⟩ := build k w ends
  let t := fun i => ticket (r i) (a i) (Trail.start (a i))
  have e : ∀ i, Valid (r i) (t i) := fun i =>
    ⟨a i,Trail.start (a i),(L i).model,⟨fun _ => HEq.rfl,firstFits _ _,ok i,.first⟩,pos i,rfl⟩
  obtain ⟨n,hn,fee⟩ := funded
  obtain ⟨y,hy,e⟩ := b.run w.room_num t e (Trail.save (firstMask u) u.entry.toData ring) hn fee
  change ∀ i, ∃ z : Stack.Reply (a i).solutions, (a i).output z.answer = y i at e
  choose z hz using e
  exact ⟨fun i => (z i).answer,hy.congr fun i => (hz i).symm,fun i => (z i).2⟩

theorem traversal (k : Step) : Traversal := by
  intro α Γ Q ends a ok h scale fund
  obtain ⟨l,ys,p,R,D,z,y,c,v,d,f⟩ := h
  let L := fun i => Trail.Ledger.mk (l i) (z.distinct i) (ys i) (p i) (R i) (D i)
  have u : Trail.Base Γ L := ⟨z,y,c,v,d⟩
  apply solvedSplit (bit_isZero z.toData.dimension)
  · exact (z.toData.pull (e := Subtype.val) ⟨id,fun _ _ => rfl⟩).null fun i => i.property
  let g := @Subtype.val α (fun i => (a i).v.d ≠ 0)
  have inc : Inclusion Γ (Γ.reindex g) g := ⟨id,fun _ _ => rfl⟩
  obtain ⟨n,hn,fee⟩ := fund
  exact solve k (ends.pull inc) (fun i => ok (g i)) (u.pull inc) (f.weaken inc)
    (scale.transport inc (fun _ => rfl)) ⟨n ∘ g,hn.weaken inc,fun i => fee (g i)⟩
    (fun i => Nat.pos_of_ne_zero i.property)
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
