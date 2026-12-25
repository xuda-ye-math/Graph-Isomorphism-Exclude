module

public import GIE.Layers.Points
public import GIE.Layers.Change

@[expose] public section

/-! # The diagonal of two actions has a linear list of one-letter tuples -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
open GI.LogSquared GI.LogSquared.QuotientChief
variable {e : α → Gap}

theorem _root_.GIE.Wire.Records.tabulate {A : α → Type} {f : ∀ i, A i → Bits}
    (x : ∀ i, Fin (m i) → A i) (hm : Num Γ m)
    (h : Word (Γ.bindFin m) (fun z => f z.1 (x z.1 z.2))) :
    Wire.Records Γ f (fun i => (List.finRange (m i)).map (x i)) := by
  have v := Word.tabulateFin hm (f := fun i j => frame (f i (x i j))) (h.length.put.append h)
  exact (hm.put.append v).congr fun i => by
    simp [records,List.flatMap_def,List.ofFn_eq_map,Function.comp_def]

variable {u : α → ℕ} {a d : ∀ i, (e i).R →* Perm (Fin (u i))}

theorem letter_word {x : ∀ i, Fin (u i)} (h : Num Γ (fun i => (x i).val)) :
    Word Γ (fun i => Tuples.arg (letter (x i))) :=
  ((Num.const Γ 1).put.append (h.put.length.put.append h.put)).congr fun i => by
    simp [Tuples.arg,Tuples.letter,letter,records,GI.RAM.First.Labels.frame]

theorem points_word (hu : Num Γ u) (h : Images (e := e) Γ a)
    {x : ∀ i, Fin (m i) → Fin (u i)} (hm : Num Γ m)
    (hw : Num (Γ.bindFin m) (fun z => (x z.1 z.2).val)) :
    Shown Γ (fun i => (e i).points (a i) (x i)) := by
  refine ⟨hu,.const Γ 1,h,?_⟩
  exact Wire.Records.tabulate (m := m) (Γ := Γ) (A := fun i => Tuples.Tuple 1 (u i))
    (f := fun _ => Tuples.arg) (fun i j => letter (x i j))
    hm (letter_word (u := fun z : Pos m => u z.1) (x := fun z => x z.1 z.2) hw)

theorem pair_table {g : ∀ i, (e i).R} (hu : Num Γ u)
    (h : Scan.Table Γ (fun i => a i (g i))) (j : Scan.Table Γ (fun i => d i (g i))) :
    Scan.Table Γ (fun i => (e i).pairAction (a i) (d i) (g i)) := by
  let n i := u i*u i
  apply Scan.table (hu.mul hu)
  obtain ⟨x,y⟩ := digits (m := fun z => u z.1) (j := Sigma.snd)
    (hu.liftFin n) (Num.finIndex Γ n)
  have l := (h.liftFin n).apply (j := fun z => z.2.divNat) x
  have r := (j.liftFin n).apply (j := fun z => z.2.modNat) y
  exact r.add ((hu.liftFin n).mul l)

theorem pair_images (l : ∀ i, List (e i).R) (hu : Num Γ u)
    (h : PermList Γ (fun i => (l i).map (a i))) (k : PermList Γ (fun i => (l i).map (d i))) :
    PermList Γ (fun i => (l i).map ((e i).pairAction (a i) (d i))) := by
  let n i := (l i).length
  have v := mapped_entry l (fun i => a i) h hu
  have w := mapped_entry l (fun i => d i) k hu
  have c : Num Γ n := h.count.congr fun _ => List.length_map _
  apply Atom.Probe.mapTables (l := l) (fun i => (e i).pairAction (a i) (d i)) c
  exact pair_table (e := fun z : Pos n => e z.1) (a := fun z => a z.1) (d := fun z => d z.1)
    (g := fun z => (l z.1).get z.2) (hu.liftFin n) v w

theorem diagonal_word (hu : Num Γ u) (h : Images (e := e) Γ a) (k : Images (e := e) Γ d)
    (f : ∀ i, ∀ g ∈ (e i).P, a i g = d i g) (z : ∀ i, ∃ g, a i g ≠ d i g) :
    Shown Γ (fun i => ((e i).diagonal (a i) (d i) (f i) (z i)).mark) := by
  have w := Num.finIndex Γ u
  exact points_word (e := e) (a := fun i => (e i).pairAction (a i) (d i)) (m := u)
    (x := fun _ j => finProdFinEquiv (j,j)) (hu.mul hu)
    (pair_images (e := e) (a := a) (d := d) (fun i => (acting (e i).group).gens) hu h k) hu (w.add ((hu.liftFin u).mul w))

end GIE.Descent.Gap
