module

public import GIE.Columns.Set

@[expose] public section

/-! # Counted lists of monomials -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

abbrev Name (u : ℕ) := Finset (Fin u)

def code {u : ℕ} (l : List (Name u)) := records roster l
abbrev Written (Γ : Context α) {u : α → ℕ} (l : ∀ i, List (Name (u i))) :=
  Records Γ (fun _ => roster) l

theorem code_length {u : ℕ} (l : List (Name u)) :
    (code l).length ≤ l.length+1 + l.length*(2*(u+1+u*u)+1) := by
  rw [code, records_length]
  apply Nat.add_le_add_left
  let b := 2*(u+1+u*u)+1
  have h := (l.map (fun x => 2*(roster x).length+1)).sum_le_length_nsmul b (by
    intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (roster_bound x)) _)
  simpa only [List.length_map,smul_eq_mul] using h

variable {l : ∀ i, List (Name (u i))}

theorem read_entry (h : Written Γ l) {j : ∀ i, Fin (l i).length}
    (hj : Num Γ (fun i => (j i).val)) :
    SetWord Γ (fun i => (l i).get (j i)) := h.get (i := j) hj

theorem read_entries (h : Written Γ l) :
    SetWord (Γ.bindFin (fun i => (l i).length)) (fun i => (l i.1).get i.2) :=
  h.entries

theorem seed (hu : Num Γ u) :
    Written Γ (fun i => initial (List.finRange (u i))) := by
  let f := fun i (x : Fin (u i)) => frame (roster {x})
  let bnd := fun i => (List.finRange (u i)).length
  have w := single (x := fun z : Σ i, Fin (bnd i) => (List.finRange (u z.1)).get z.2)
    (hu.liftFin bnd) ((Num.finIndex Γ bnd).congr fun _ => by simp)
  have b := Restrict.flatMap_word (l := fun i => List.finRange (u i)) (f := f)
    (Coeff.fin_length hu) (Word.append (Word.length w).put w)
  apply ((hu.add (Num.const _ 1)).put.append
    ((Word.append (Word.length (empty hu)).put (empty hu)).append b)).congr
  intro i
  simp only [initial,records,List.length_cons,List.length_map,List.length_finRange,
    List.flatMap_cons,List.flatMap_map]
  rfl

theorem square_list (hu : Num Γ u) (h : Written Γ l) :
    Written Γ (fun i => pairs (l i)) := by
  let m := fun i => (l i).length
  let n := fun z : Σ i, Fin (m i) => m z.1
  let f := fun i (s t : Name (u i)) => frame (roster (s ∪ t))
  have both := join ((hu.liftFin m).liftFin n)
    ((read_entries h).liftFin n) (read_entries (h.liftFin m))
  have inside := Restrict.flatMap_word (Γ := Γ.bindFin m) (l := fun z => l z.1)
    (f := fun z => f z.1 ((l z.1).get z.2)) (h.count.liftFin m)
    (Word.append (Word.length both).put both)
  have all := Restrict.flatMap_word (l := l)
    (f := fun i s => (l i).flatMap (f i s)) h.count inside
  apply ((h.count.mul h.count).put.append all).congr
  intro i
  simp only [records,pairs_length,pow_two]
  simp only [pairs,List.flatMap_assoc]
  simp only [List.flatMap_map]
  rfl

end GIE.Columns
