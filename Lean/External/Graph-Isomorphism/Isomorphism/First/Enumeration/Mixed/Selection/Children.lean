module

public import Isomorphism.First.Enumeration.Mixed.Selection.Parents
public import Isomorphism.First.Enumeration.Mixed.Selection.Panel

@[expose] public section

/-!
# Displaying ordered children and their unions
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

variable {α : Type} {Γ : Context α} {u : α → World} {a : ∀ i, (u i).Level}

abbrev codeFin {n : ℕ} (j : Fin n) := Codec.nat.put j.val

theorem ranks {n : α → ℕ} (hn : Num Γ n) :
    Archive.Visible Γ (fun _ => codeFin) (fun i => List.finRange (n i)) := by
  let k := fun i => (List.finRange (n i)).length
  apply Archive.visible (hn.congr fun _ => List.length_finRange.symm)
  have r : Num (Γ.bindFin k) (fun z => ((List.finRange (n z.1)).get z.2).val) :=
    (Num.finIndex Γ k).congr fun _ => by simp
  exact r.put

namespace View

variable (h : View Γ a) (s : ∀ i, 2 ≤ (a i).n)
    (j : ∀ i, Fin ((a i).m (s i))) (hj : Num Γ (fun i => (j i).val))
include h s hj

theorem fiber : Archive.Visible Γ (fun _ => codeFin)
    (fun i => (((a i).parent (s i)).children (j i)).points) := by
  let l := fun i => List.finRange (a i).n
  let n := fun i => (l i).length
  have r := ranks h.count
  apply Archive.Visible.filter r (fun i x => decide (((a i).parent (s i)).parent x = j i))
  have p := ((h.parents s).liftFin n).atPoint (x := fun z => (l z.1).get z.2)
    ((Num.finIndex Γ n).congr fun z => by simp [l])
  apply (bit_eq_num p (hj.liftFin n)).congr
  intro z
  rw [decide_eq_true_eq,Fin.val_inj]

theorem panel : Panel Γ (u := u)
    (fun i => (a i).names.parent ((a i).parent (s i)) (j i)) := by
  let l := fun i => (((a i).parent (s i)).children (j i)).points
  let n := fun i => (l i).length
  have r := h.fiber s j hj
  refine ⟨Sheet.make (Archive.Visible.count r) ?_,
    fun i => (((a i).parent (s i)).count_le (j i)).trans (a i).bounded⟩
  exact (h.table.liftFin n).read (fun z => (l z.1).get z.2)
    ((Archive.Visible.entries r).headField.congr fun _ => by
      simpa only [List.append_nil] using field_zero _ [])

theorem above (d : Input Γ u) :
    Shown Γ (fun i => (u i).B) (fun i => ((a i).next (s i)).names.cell (j i)) := by
  let k := fun i => (u i).B.n
  let n := fun z : Σ i, Fin (k i) => (a z.1).n
  apply Shown.make d.degree
  have f := ((h.parents s).liftFin k).liftFin n
  have p := f.atPoint (x := Sigma.snd) (Num.finIndex (Γ.bindFin k) n)
  have q := Shown.atSlot (h.table.liftFin k).all (fun z => z.1.2)
    ((Num.finIndex Γ k).liftFin n)
  apply (bit_exists (Γ := Γ.bindFin k) (n := n) (q := fun z x =>
    (((a z.1).parent (s z.1)).parent x).val = (j z.1).val ∧
      (u z.1).B.slot z.2 ∈ (a z.1).names.cell x) (h.count.liftFin k)
    (bit_and (bit_eq_num p ((hj.liftFin k).liftFin n)) q)).congr
  intro z
  apply congrArg bit
  apply propext
  exact (exists_congr fun _ => and_congr_left' Fin.val_inj).trans
    ((a z.1).names.mem_above _ _ _).symm

omit hj in
theorem next (d : Input Γ u) : View Γ (u := u) (fun i => (a i).next (s i)) := by
  let m := fun i => (a i).m (s i)
  exact ⟨Sheet.make (h.size s) ((h.liftFin m).above (fun z => s z.1) Sigma.snd
    (Num.finIndex Γ m) (d.liftFin m)),h.upper s⟩

omit hj in
theorem candidates (d : Input Γ u) : Cover.Roster Γ (fun i => (u i).B)
    (fun i => ((a i).names.parents ((a i).parent (s i))).flatMap (u i).scan) := by
  let m := fun i => (a i).m (s i)
  let p := fun i j => (u i).scan ((a i).names.parent ((a i).parent (s i)) j)
  have r := (h.liftFin m).panel (fun z => s z.1) Sigma.snd (Num.finIndex Γ m)
  exact Archive.Visible.congr (concat (A := fun i => (u i).B) p (h.size s)
    (r.candidates (d.liftFin m))) fun i => by rw [Labels.parents,List.flatMap_map]

end View

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
