module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Slot
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Chart
public import GIMachine.First.Atom.Probe.Tables
public import GIReduce.Bound.Ordinary.Elementary.Directions

@[expose] public section

/-!
# Local differences in the entry chart

Conjugation by a lifted generator is evaluated before passing to the
factor. This permits direct use of the supplied handles even when the
displayed generators of the factor are redundant.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Layer GI.Faithful.Ordinary.Elementary
open GI.RAM.First GI.RAM.First.Image

namespace Local

variable {d : ℕ} {j : Internal d} {B U : Slice j.base} [B.VectorLayer U]

theorem difference_project (g x : B.cover.group) (y : Slots.Space B U)
    (hx : B.cover.project x = y.toMul.val) :
    B.cover.project (g⁻¹*x*g*x⁻¹) = ((Slots.action B U).act g y - y).toMul.val := by
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,hx,sub_eq_add_neg]
  change _ = ((Slots.action B U).act g y).toMul.val * y.toMul.val⁻¹
  exact congrArg (· * y.toMul.val⁻¹) (Slots.act B U g y).symm

end Local

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}

namespace Fields

variable (h : Fields Γ u)
include h

theorem chart : GI.RAM.First.Quartic.Inflation.Affine.Chart Γ (fun i => (u i).x.u.single (u i).a.hd)
    (fun i => (u i).q.lower) (fun i => (u i).q.upper)
    (fun i => Entry.position (u i).x.u (u i).a.hd) :=
  ⟨⟨h.size,Num.const Γ 1,Num.const Γ 0⟩,h.entry.prime,h.lower,h.upper⟩

end Fields

namespace Local

variable {d : α → ℕ} {j : ∀ a, Internal (d a)} {hd : ∀ a, 5 ≤ d a}
    {B U : ∀ a, Slice (j a).base} [v : ∀ a, (B a).VectorLayer (U a)]
    (h : GI.RAM.First.Quartic.Inflation.Affine.Chart Γ (fun i => (j i).single (hd i)) B U
      (fun i => Entry.position (j i) (hd i)))

include h

set_option maxHeartbeats 650000 in
theorem difference (g : ∀ a, (j a).base.cover.group)
    (hg : Scan.Table Γ (fun a => (j a).cover.group.subtype (g a))) :
    Word Γ (fun a => GI.RAM.Quartic.Elimination.rows ((B a).chart (U a)).tests
      (((B a).chart (U a)).gens.map fun y => (Slots.action (B a) (U a)).act (g a) y - y)) := by
  let k := fun a => (U a).handles.length
  let x := fun z : Σ a, Fin (k a) => (U z.1).handles.get z.2
  let r := fun a => ((B a).suffix (U a) ((B a).characteristic (U a))).row
  let f := fun a y => (Slots.action (B a) (U a)).act (g a) (r a y) - r a y
  have hx := Solvable.handle (J := fun z : Σ a, Fin (k a) => (j z.1).base)
    (U := fun z => U z.1) (h.degree.liftFin k) (h.upper.liftFin k) Sigma.snd (Num.finIndex Γ k)
  have hn := h.degree.liftFin k
  have hl := hg.liftFin k
  have hm := (((hl.inv hn).mul hx hn).mul hl hn).mul (hx.inv hn) hn
  have hw := (h.lift k).read (v := fun z => v z.1)
    (fun z => (g z.1)⁻¹*(x z).val*(g z.1)*(x z).val⁻¹) hm
    (fun z => f z.1 (x z))
    (fun z => difference_project (B := B z.1) (U := U z.1) _ _ (r z.1 (x z)) rfl)
  apply (GI.RAM.First.Quartic.Inflation.Affine.collect Codec.nat.list (fun a => (U a).handles)
    (fun a y => GI.RAM.First.Quartic.Inflation.Affine.values ((B a).chart (U a)) (f a y))
    (Solvable.handle_count h.upper) hw).congr
  intro a
  change _ = Codec.nat.list.list.put ((((U a).handles.map (r a)).map
    (fun y => (Slots.action (B a) (U a)).act (g a) y - y)).map
      (GI.RAM.First.Quartic.Inflation.Affine.values ((B a).chart (U a))))
  rw [List.map_map,List.map_map]
  rfl

end Local

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
