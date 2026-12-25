module

public import Isomorphism.First.Quartic.Ordinary.RowRecover.Joint
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Selected

@[expose] public section

/-!
# Recovering supported corrections

A row need not contain a point and the active set need not cover
the full point domain. The selected lists are therefore computed
from the incidence matrix, in the original point order.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus.Data

open Formula First First.Image First.Atom.Pointwise GI.Faithful GI.Faithful.Linked
open GI.Quartic.OrdinaryRAM.Regular.Rows.Panel (atIndex index_value)

variable {α : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ a, Group (G a)] [∀ a, Group (Q a)]
    {t : ∀ a, Linked.Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)}
    (h : Data Γ t)
include h

theorem selected (p : ∀ a, Fin (n a) → Bool)
    (hp : Num (Γ.bindFin fun a => (List.finRange (n a)).length)
      (fun z => bit (p z.1 (atIndex z.2) = true))) :
    Word Γ (fun a => Codec.nat.list.put (indices (t a)
      ((List.finRange (n a)).filter (p a)))) := by
  let l := fun a => (List.finRange (n a)).length
  have hx := (h.degree.liftFin l).add (index_value n)
  apply (Atom.Pointwise.select (l := fun a => List.finRange (n a)) p
    (fun a y => Codec.nat.put (m a + y.val)) (h.pointCount.congr fun _ =>
      List.length_finRange.symm) (hp.congr fun z => by
        cases p z.1 (atIndex z.2) <;> simp [bit]) hx.put).congr
  intro a
  rw [indices_eq]
  change _ = Codec.nat.put (List.map _ _).length ++ (List.map _ _).flatMap Codec.nat.put
  rw [List.length_map,List.flatMap_map]

theorem region (p : ∀ a, Fin (k a) → Bool)
    (hp : Word Γ (fun a => List.ofFn (p a))) :
    Word Γ (fun a => Codec.nat.list.put (indices (t a) ((t a).region (p a)))) := by
  let l := fun a => (List.finRange (n a)).length
  let v := fun z : Σ a, Fin (l a) => k z.1
  let x := fun z : Σ a, Fin (l a) => atIndex z.2
  have hi := Num.finIndex (Γ.bindFin l) v
  have hy := ((h.liftFin l).liftFin v).incidenceAt Sigma.snd (fun z => x z.1) hi
    ((index_value (Γ := Γ) n).liftFin v)
  have ht := letter ((hp.liftFin l).liftFin v) Sigma.snd hi
  apply h.selected (fun a y => (List.finRange (k a)).any fun b =>
    p a b && (t a).incidence b y)
  apply (First.Quartic.LabelScheme.bit_exists (q := fun z i =>
    p z.1 i = true ∧ (t z.1).incidence i (x z) = true)
    (h.rowCount.liftFin l) (bit_and ht hy)).congr
  intro a
  simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,x]

theorem active : Word Γ (fun a => Codec.nat.list.put (indices (t a) (t a).active)) := by
  apply h.region (fun _ _ => true)
  exact letters (f := fun _ _ => true) h.rowCount
    ((Num.const _ 1).congr fun _ => (bit_true rfl).symm)

theorem hidden : PermList Γ (fun a => (t a).hidden.map (t a).cover) :=
  h.fix _ h.cover _ h.active

variable (i : ∀ a, Fin (k a)) (hi : Num Γ (fun a => (i a).val))
include hi

theorem row : Word Γ (fun a => Codec.nat.list.put (indices (t a) ((t a).points (i a)))) :=
  h.selected (fun a => (t a).incidence (i a))
    ((h.liftFin fun a => (List.finRange (n a)).length).incidenceAt (fun z => i z.1) (fun z => atIndex z.2)
      (hi.liftFin _) (index_value n))

theorem other : Word Γ (fun a => Codec.nat.list.put (indices (t a) ((t a).other (i a)))) := by
  apply h.region (fun a j => decide (j ≠ i a))
  apply letters h.rowCount
  apply (bit_not (First.Quartic.LabelScheme.bit_eq_num (Num.finIndex Γ k) (hi.liftFin k))).congr
  intro a
  simp only [decide_eq_true_eq,Fin.val_inj,ne_eq]

theorem support : PermList Γ (fun a => ((t a).support (i a)).map (t a).cover) :=
  h.fix _ h.cover _ (h.other i hi)

theorem adjust (g : ∀ a, G a) (hg : Scan.Table Γ (fun a => (t a).cover (g a))) :
    Scan.Table Γ (fun a => (t a).cover ((t a).adjust (i a) (g a))) := by
  let l := fun a => (t a).support (i a)
  have hw := Atom.Recover.recover (fun a => both (t a)) l
    (fun a => ((t a).points (i a)).map Sum.inr) (fun a => Linked.Input.tailPoints (m a) (n a))
    g (h.degree.add h.pointCount) (h.jointList l (h.support i hi)) (h.row i hi)
    (original_points (fun a => view (t a).coverNumbered) (fun a => (t a).S.points)
      (fun _ => Equiv.refl _) h.degree) (h.jointElement g hg)
  exact left_table (m := n) h.degree hw (fun a => act_left (t a) ((t a).adjust (i a) (g a)))

end GI.RAM.Quartic.Focus.Data

