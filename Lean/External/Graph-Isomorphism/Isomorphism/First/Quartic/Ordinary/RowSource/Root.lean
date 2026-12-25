module

public import Isomorphism.First.Quartic.Ordinary.RowSource.Top
public import Isomorphism.First.Quartic.Ordinary.RowSource.First
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Packet
public import Isomorphism.Quartic.Model.Entry.Key

@[expose] public section

/-!
# Recovering the initial top action

Only the initial frames have this special form. A one-slot frame has
no top points. At any other entry each slot is occupied and the given
top is the action on slots. Evaluation at the first point of the slot
therefore gives the exact numbered image.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

namespace TopData

section Point

variable {d : ℕ} {j : Internal d} {F : Frame j}

private theorem occupied (h : Large.Entry F) (a : Fin F.degree) :
    F.degree = F.m ∧ Function.Surjective F.owner ∧ HEq F.top F.slots := by
  have hz : F.degree ≠ 0 := Nat.ne_of_gt (Nat.zero_le a.val |>.trans_lt a.isLt)
  have hm : F.m ≠ 1 := fun he => hz (h.degree.trans (ite_eq_left he))
  exact ⟨h.degree.trans (ite_eq_right hm),h.owner.resolve_left hm,h.top.resolve_left hz⟩

private theorem aligned {G : Type} [Group G] {n m : ℕ}
    (f : G →* Perm n) (g : G →* Perm m) (hn : n = m) (h : HEq f g)
    (y : G) (a : Fin n) :
    (g y (a.cast hn)).val = (f y a).val := by
  subst m
  cases eq_of_heq h
  rfl

end Point

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ}
    {j : ∀ i, Internal (d i)} {F : ∀ i, Frame (j i)}

theorem entryDegree (he : ∀ i, Large.Entry (F i))
    (hk : Word Γ (fun i => FrameTable.Promotion.key (F i).owner)) :
    Num Γ (fun i => (F i).degree) := by
  have hm := Visible.slots hk
  exact (hm.iteEq (Num.const Γ 1) (Num.const Γ 0) hm).congr fun i => (he i).degree.symm

theorem entryTable (he : ∀ i, Large.Entry (F i))
    (hk : Word Γ (fun i => FrameTable.Promotion.key (F i).owner))
    (hn : Num Γ (fun i => (j i).degree)) (g : ∀ i, (j i).cover.group)
    (hg : Scan.Table Γ (fun i => (j i).cover.group.subtype (g i))) :
    Scan.Table Γ (fun i => (F i).top (g i)) := by
  let k := fun i => (F i).degree
  let a := fun z : Σ i, Fin (k i) => z.2.cast (occupied (he z.1) z.2).1
  let o := fun z : Σ i, Fin (k i) => (F z.1).owner
  obtain ⟨v,hv,ho⟩ := Visible.preimage (Γ := Γ.bindFin k) (o := o)
    (hk.liftFin k) (hn.liftFin k) (fun z => (occupied (he z.1) z.2).2.1)
    a (Num.finIndex Γ k)
  have h₁ := (hg.liftFin k).apply (j := v) hv
  have h₂ := Visible.owner (Γ := Γ.bindFin k) (o := o) (hk.liftFin k)
    (fun z => (g z.1).val (v z)) h₁
  apply Scan.table (entryDegree he hk)
  apply h₂.congr
  intro z
  dsimp only [o]
  rw [(F z.1).equivariant,show (F z.1).owner (v z) = a z from ho z]
  exact aligned (F z.1).top (F z.1).slots (occupied (he z.1) z.2).1
    (occupied (he z.1) z.2).2.2 (g z.1) z.2

set_option maxHeartbeats 800000 in
theorem ofEntry (hd : ∀ i, 5 ≤ d i) (he : ∀ i, Large.Entry (F i))
    (h : Word Γ (fun i => packet (F i))) : TopData Γ F := by
  obtain ⟨hk,hr⟩ := GI.RAM.Quartic.Aligned.Common.Fields.split
    (w := fun i => FrameTable.Promotion.key (F i).owner)
    (tail := fun i => Driver.frame (FrameTable.installedVector (F i)) ++
      (j i).payload.encode) h
  have hw := (GI.RAM.Quartic.Aligned.Common.Fields.split hr).2
  let x : α → Large.Linear.Engine.Sample := fun i => ⟨d i,hd i,j i⟩
  have r := Large.Linear.Engine.parse (x := x) hw
  let l := fun i => (j i).cover.generators
  let t := fun i (g : (j i).cover.group) => (j i).cover.group.subtype g
  have hn := Atom.Probe.count (l := l) (f := t) r.generators
  have hv := Atom.Probe.entries (l := l) (f := t) r.generators r.n
  refine ⟨entryDegree he hk,Atom.Probe.mapTables (l := l) (fun i => (F i).top) hn ?_⟩
  let k := fun i => (l i).length
  exact entryTable (α := Σ i, Fin (k i)) (Γ := Γ.bindFin k)
    (d := fun z => d z.1) (j := fun z => j z.1) (F := fun z => F z.1)
    (fun z => he z.1) (hk.liftFin k)
    (r.n.liftFin k) (fun z => (l z.1).get z.2) hv

end TopData

end GI.Quartic.OrdinaryRAM.Regular.Layers
