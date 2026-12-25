module

public import GIE.Groups.Trials

@[expose] public section

/-! # Packing row-major successful trials including an empty chain -/

noncomputable section
namespace GIE.Groups

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Boundary
open GIE.Pieces GIE.Cores

open GIE.Lists GIE.Trees
open GIE.Search GI.Recovery

variable (L : Port) (R : CoprimeSolver) {l c : ℕ} (S : Backend.Tables l)

theorem tabulate {v : ∀ i, Fin (m i) → List (Maps (n i))} (h : Num Γ m)
    (a : PermList (Γ.bindFin m) (fun z => v z.1 z.2)) :
    PermList Γ (fun i => (List.finRange (m i)).flatMap (v i)) := by
  have hc := h.sumFin (f := fun i j => (v i j).length) a.count
  have b := Word.tabulateFin h
    (f := fun i j => (v i j).flatMap (Codec.permutation (n i)).put) (readNat a).2
  apply (hc.put.append b).congr
  intro i
  change _ = Codec.nat.put _ ++ List.flatMap _ _
  rw [List.length_flatMap,List.flatMap_assoc,← Fin.sum_ofFn,List.ofFn_eq_map]
  rw [List.ofFn_eq_map,← List.flatMap_def]

theorem single {a : ∀ i, Option (Maps (n i))}
    (h : Word Γ (fun i => (Codec.answer (n i)).put (a i))) :
    PermList Γ (fun i => (a i).toList) := by
  have absent := Truth.eq h (Word.bit _ false)
  have c := absent.number (Num.const _ 0) (Num.const _ 1)
  apply (c.put.append (h.drop (Num.const _ 1))).congr
  intro i
  dsimp only
  cases a i <;> simp [Codec.answer,Codec.option,Codec.list]

def matrix {v : ℕ} (q : Trials v) := grid fun i j => (Codec.answer v).put (q i j)

theorem read_trials {s : ∀ i, Trials (n i)} (h : Num Γ n)
    (a : Word Γ (fun i => matrix (s i))) : PermList Γ (fun i => collect (s i)) := by
  have v : Grid Γ (fun i x y => (Codec.answer (n i)).put (s i x y)) := a
  apply tabulate (v := fun i x => (List.finRange (n i)).filterMap (s i x)) h
  simp only [List.filterMap_eq_flatMap_toList]
  apply tabulate (h.liftFin n)
  exact single (a := fun z : Pos (next n) => s z.1.1 z.1.2 z.2)
    (((v.lift n).lift (next n)).get (x := fun z => z.1.2) (y := Sigma.snd) (ix Γ n) (iy Γ n))

end GIE.Groups
