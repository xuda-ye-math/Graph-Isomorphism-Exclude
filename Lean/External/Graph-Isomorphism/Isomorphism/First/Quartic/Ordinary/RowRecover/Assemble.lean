module

public import Isomorphism.First.Quartic.Ordinary.RowRecover.Select
public import GIMachine.Quartic.Solvable.Multiplicative.Power

@[expose] public section

/-!
# Assembly and homogeneous generators

Products of the supported corrections use the order of the row list.
The representative is recomputed after multiplication by each top
generator. Dividing by the first representative gives the required
homogeneous lift.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus.Data

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open GI.Quartic.OrdinaryRAM.Regular.Rows.Panel (atIndex index_value collect)

variable {α : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ a, Group (G a)] [∀ a, Group (Q a)]
    {t : ∀ a, Linked.Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)}
    (h : Data Γ t)
include h

omit h in
theorem product (R : ∀ a, Numbered (d a) (m a) (G a))
    (l : ∀ a, List (G a)) (hm : Num Γ m) (hl : PermList Γ (fun a => (l a).map (R a).action)) :
    Scan.Table Γ (fun a => (R a).action (l a).prod) := by
  let v := fun a => view (R a)
  have hw : PermList Γ (fun a => (l a).map (v a).act) := by
    apply Word.congr hl
    intro a
    simp only [v,view_act]
  have e := (Solvable.Multiplicative.source_data v hm).prod l
    (hl.count.congr fun _ => List.length_map _)
    (Atom.Probe.entries (l := l) (f := fun a => (v a).act) hw hm)
  exact e.congr fun a => by simp only [Solvable.Multiplicative.source,v,view_act]

variable {M : ∀ a, Fin (k a) → Fin (k a) → Answer (G a)}
    (hw : Word Γ (fun a => matrix (t a) (M a)))
    (q : ∀ a, Q a) (hq : Scan.Table Γ (fun a => (t a).numbered.action (q a)))
include hw hq

theorem corrections : PermList Γ (fun a => ((List.finRange (k a)).map
    ((t a).S.correction ((t a).operations (M a)) (q a))).map (t a).cover) := by
  let l := fun a => (List.finRange (k a)).length
  let f := fun a i => (t a).cover ((t a).S.correction ((t a).operations (M a)) (q a) i)
  have hd := (h.liftFin l).correction (fun z => q z.1) (hq.liftFin l)
    (hw.liftFin l) (fun z => atIndex z.2) (index_value k)
  apply Word.congr (Atom.Probe.mapTables (l := fun a => List.finRange (k a))
    f (h.rowCount.congr fun _ => List.length_finRange.symm) hd)
  intro a
  dsimp only [f]
  rw [List.map_map]
  rfl

theorem assemble : Scan.Table Γ (fun a => (t a).cover
    ((t a).S.assemble ((t a).operations (M a)) (List.finRange (k a)) (q a))) := by
  have hp := product (fun a => (t a).coverNumbered) _ h.degree (h.corrections hw q hq)
  apply Word.congr (hp.mul (h.pick q hq) h.degree)
  intro a
  simp only [System.assemble,map_mul]
  rfl

theorem delta (y : ∀ a, Q a) (hy : Scan.Table Γ (fun a => (t a).numbered.action (y a))) :
    Scan.Table Γ (fun a => (t a).cover ((t a).S.delta ((t a).operations (M a))
      (List.finRange (k a)) (q a) (y a))) := by
  have hp := h.assemble hw (fun a => y a * q a)
    (Word.congr (hy.mul hq h.topDegree) (fun _ => by simp only [map_mul]))
  apply Word.congr (hp.mul ((h.assemble hw q hq).inv h.degree) h.degree)
  intro a
  simp only [System.delta,map_mul,map_inv]

theorem deltaList (l : ∀ a, List (Q a))
    (hl : PermList Γ (fun a => (l a).map (t a).numbered.action)) :
    PermList Γ (fun a => ((l a).map ((t a).S.delta ((t a).operations (M a))
      (List.finRange (k a)) (q a))).map (t a).cover) := by
  let v := fun a => (l a).length
  let f := fun a y => (t a).cover ((t a).S.delta ((t a).operations (M a))
    (List.finRange (k a)) (q a) y)
  have hd := (h.liftFin v).delta (hw.liftFin v) (fun z => q z.1) (hq.liftFin v)
    (fun z => (l z.1).get z.2) (Atom.Probe.entries (l := l) (f := fun a => (t a).numbered.action) hl h.topDegree)
  apply Word.congr (Atom.Probe.mapTables (l := l) f (hl.count.congr fun _ => List.length_map _) hd)
  intro a
  dsimp only [f]
  rw [List.map_map]
  rfl

end GI.RAM.Quartic.Focus.Data

