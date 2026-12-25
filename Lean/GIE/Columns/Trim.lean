module

public import GIE.Columns.Support
public import GIE.Machine.RecordsFilter
public import GIMachine.Quartic.Elimination.Suffix

@[expose] public section

/-! # Computing the retained column names from suffix tests -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

open scoped Classical

def outside {I V : Type} (K : Type) [Field K] [AddCommGroup V] [Module K V]
    (v : I → V) (l : List I) (j : Fin l.length) : Prop :=
  v (l.get j) ∉ rowSpan K ((l.map v).drop (j.val+1))

theorem select_pivots {I V : Type} (K : Type) [Field K] [AddCommGroup V] [Module K V]
    (v : I → V) (l : List I) :
    Wire.select l.get (outside K v l) = pivots K v l := by
  induction l with
  | nil => simp [Wire.select,pivots]
  | cons x l ih =>
    have eq (j : Fin l.length) : outside K v (x::l) j.succ ↔ outside K v l j := by
      simp [outside,List.drop_succ_cons]
    rw [pivots,← ih]
    simp only [Wire.select,List.length_cons,List.ofFn_succ,List.flatten_cons]
    have ez : outside K v (x::l) 0 ↔ v x ∉ rowSpan K (l.map v) := by simp [outside]
    by_cases h : v x ∈ rowSpan K (l.map v) <;> simp [eq,ez,h]

variable [∀ i, Fact (p i).Prime] {A : ∀ i, Support (u i)}
  {l : ∀ i, List (Name (u i))}

theorem value_rows (hp : Num Γ p) (hu : Num Γ u) (ha : Listed Γ A) (hl : Written Γ l) :
    Word Γ (fun i => Elimination.rows ((A i).space (ZMod (p i))).coords.tests
      ((l i).map (values (ZMod (p i)) (A i).family))) := by
  let n i := (l i).length
  have zz := value_word (Γ := Γ.bindFin n) (p := fun z => p z.1) (u := fun z => u z.1) (s := fun z : Σ i, Fin (n i) => (l z.1).get z.2) (hp.liftFin n) (hu.liftFin n) (A := fun z => A z.1)
      (ha.liftFin n) (read_entries hl)
  exact Elimination.map_rows (p := p) (V := fun i => (A i).family → ZMod (p i)) (I := fun i => Name (u i))
    (l := l) (cs := fun i => ((A i).space (ZMod (p i))).coords.tests)
    (fun i => values (ZMod (p i)) (A i).family) hl.count
    zz

theorem choose (hp : Num Γ p) (hu : Num Γ u) (ha : Listed Γ A) (hl : Written Γ l) :
    Written Γ (fun i => trim (ZMod (p i)) (A i).family (l i)) := by
  let n i := (l i).length
  let v := fun i => values (ZMod (p i)) (A i).family
  let c := fun i => ((A i).space (ZMod (p i))).coords
  have hv := value_rows hp hu (A := A) ha hl
  have w : Num Γ (fun i => (c i).tests.length) :=
    ha.count.congr fun i => (Space.width ((A i).space (ZMod (p i)))).symm
  have suffix := Elimination.drop_rows
    (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => (A z.1).family → ZMod (p z.1)) (cs := fun z => (c z.1).tests) (xs := fun z => (l z.1).map (v z.1))
    (w.liftFin n) (hv.liftFin n) ((Num.finIndex Γ n).add (Num.const _ 1))
  have col := value_word (Γ := Γ.bindFin n) (p := fun z => p z.1) (u := fun z => u z.1) (s := fun z : Σ i, Fin (n i) => (l z.1).get z.2) (hp.liftFin n) (hu.liftFin n)
    (A := fun z => A z.1) (ha.liftFin n) (read_entries hl)
  have chk := Elimination.member (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => (A z.1).family → ZMod (p z.1))
    (fun z => c z.1) (fun z => ((l z.1).map (v z.1)).drop (z.2.val+1))
    (fun z => v z.1 ((l z.1).get z.2)) (hp.liftFin n) suffix col
  have sel := Records.select (v := fun i => (l i).get)
    (P := fun i => outside (ZMod (p i)) (v i) (l i))
    (f := fun _ => roster) hl.count hl.entries (bit_not chk)
  exact Word.congr sel fun i => congrArg (records roster) (select_pivots _ _ _)

end GIE.Columns
