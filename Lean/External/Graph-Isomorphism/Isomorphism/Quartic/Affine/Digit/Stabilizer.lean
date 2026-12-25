module

public import Isomorphism.Quartic.Affine.Digit.Inspect
public import GIMachine.First.Quartic.Projection.Cyclic.Spread
public import GIMachine.First.Atom.Grow.Closure
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Frame

@[expose] public section

/-!
# Stabilizing the selected row

The Schreier computation keeps the original faithful permutation
numbering, and its comparisons use the induced row action. The
shortened ordered list is the input to the scalar affine solver.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.FiniteAlgebra.Transport GI.RAM.Quartic
open First.Affine.Chart

variable {α β : Type} {Γ : Context α} {Δ : Context β} {i : ℕ}

theorem members_map {G H : Type} [Group G] (S : Subgroup G) (s : List G)
    (hs : listGroup s = S) (u : G → H) : (asMembers S s hs).map (fun g => u g.val) = s.map u := by
  rw [asMembers,List.map_map]
  exact List.attach_map_val

namespace Witness

variable (z : Witness i)

abbrev groupAct := z.u.comp z.T.S.subtype

abbrev lineAct := z.groupAct.comp z.w.L.subtype

abbrev gens := asMembers z.T.S z.T.gens rfl

theorem faithful : Function.Injective z.groupAct := z.view.faithful.comp z.T.S.subtype_injective

theorem lineFaithful : Function.Injective z.lineAct := z.faithful.comp z.w.L.subtype_injective

theorem list_eq : z.gens.map z.groupAct = z.T.gens.map z.u :=
  members_map z.T.S z.T.gens rfl z.u

abbrev raw := Sift.stabilizerList z.T.outer z.w.i z.gens

theorem compressed :
    z.w.stabList.map z.groupAct = compressGenerators (z.raw.map z.groupAct) :=
  Atom.Grow.reduce_map (z.M.domain.restrict z.T.S) z.groupAct z.faithful z.raw

theorem frame_eq : z.w.frame.gens.map z.lineAct = z.w.stabList.map z.groupAct :=
  members_map z.w.L z.w.stabList z.w.stabList_exact z.groupAct

def lineFrame : Solvable.Frame where
  p := z.p
  P := z.P
  N := z.w.frame
  n := z.m
  e := z.view.e
  order := by
    have hd : z.M.points.Nodup :=
      List.Nodup.of_map z.view.e (by rw [z.view.points]; exact List.nodup_finRange _)
    change z.M.points.dedup.map z.view.e = _
    rw [List.dedup_eq_self.mpr hd,z.view.points]

theorem lineAct_eq : z.lineFrame.act = z.lineAct := by
  have e := congrArg (fun f : z.M.G →* Perm z.m =>
    (f.comp z.T.S.subtype).comp z.w.L.subtype) z.view.numbered
  exact e

end Witness

structure Marked (Γ : Context α) (z : α → Witness i) : Prop where
  basic : Visible Γ (fun a => (z a).toCase)
  parameter : Num Γ (fun a => (z a).d)
  index : Num Γ (fun a => (z a).w.i.val)

namespace Marked

variable {z : α → Witness i}

theorem of_visible (h : Visible Γ (fun a => (z a).toCase)) (hd : Num Γ (fun a => (z a).d)) :
    Marked Γ z := ⟨h,hd,Visible.selected_row h⟩

variable (h : Marked Γ z)
include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ j b, Δ.val (r j) b = Γ.val j (e b)) :
    Marked Δ (fun b => z (e b)) :=
  ⟨h.basic.pull e r hr,h.parameter.pull e r hr,h.index.pull e r hr⟩

theorem liftFin (n : α → ℕ) : Marked (Γ.bindFin n) (fun b => z b.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem generators : PermList Γ (fun a => (z a).gens.map (z a).groupAct) :=
  Word.congr h.basic.gens fun a => congrArg (Codec.permutation _).list.put (z a).list_eq.symm

theorem tests : Seed.Matches Γ (fun a => (z a).T.outer) (fun a => (z a).w.i)
    (fun a => (z a).groupAct) := by
  intro β Δ e r hr g j hg hj
  have t := h.pull (Δ := Δ) e r hr
  have gl := t.basic.outer (fun a => (z (e a)).w.i) t.index (fun a => (g a).val) hg
  have jl := t.basic.outer (fun a => (z (e a)).w.i) t.index (fun a => (j a).val) hj
  apply (First.Quartic.LabelScheme.bit_eq_num gl jl).congr
  intro a
  exact congrArg bit (propext Fin.val_inj)

theorem raw_stabilizer : PermList Γ (fun a => (z a).raw.map (z a).groupAct) := by
  have card : Num Γ (fun a => Fintype.card (z a).r.Row) :=
    h.basic.rows.congr fun _ => (Fintype.card_fin _).symm
  exact (GI.RAM.QuarticProjection.Cyclic.transversal (Γ := Γ)
    (n := fun a => (z a).m) (S := fun a => (z a).T.S) (Y := fun a => (z a).r.Row)
    (ρ := fun a => (z a).T.outer) (x := fun a => (z a).w.i)
    (u := fun a => (z a).groupAct) (fun a => (z a).gens)
    h.basic.parent.degree card h.tests h.generators).2

theorem stabilizer : PermList Γ (fun a => (z a).w.stabList.map (z a).groupAct) :=
  Word.congr (h.raw_stabilizer.compressed h.basic.parent.degree) fun a =>
    congrArg (Codec.permutation _).list.put (z a).compressed.symm

theorem lineGenerators : PermList Γ (fun a => (z a).w.frame.gens.map (z a).lineAct) :=
  Word.congr h.stabilizer fun a => congrArg (Codec.permutation _).list.put (z a).frame_eq.symm

theorem x : Word Γ (fun a => Elimination.row (z a).r.child.coords.tests (z a).w.x) :=
  h.basic.row (fun a => (z a).w.i) h.index (fun a => (z a).v) h.basic.source

end Marked

end GI.RAM.First.Quartic.Inflation.Affine.Digit
