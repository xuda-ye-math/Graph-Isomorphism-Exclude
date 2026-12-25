module

public import GIE.Lift.Refinement
public import GIE.Arrays.Packing
public import GIE.Candidates.Read
public import GIE.Occurrences.Swaps

@[expose] public section

/-! # Scanning multiplicity labels and their moving coordinates -/

noncomputable section
namespace GIE.Lift

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Occurrences GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}

def labelWord {v : ℕ} (x : Label v) := pair (roster x.1) x.2
def labels {v w : ℕ} (f : Fin v → Label w) := Arrays.code fun j => labelWord (f j)

abbrev Given (Γ : Context α) {n m : α → ℕ} (f : ∀ i, Fin (n i) → Label (m i)) :=
  View Γ (fun i j => labelWord (f i j))

theorem injective (v : ℕ) : Function.Injective (@labelWord v) := by
  intro x y h
  obtain ⟨a,b⟩ := pair_equal.mp h
  exact Prod.ext (roster_injective v a) b

theorem board {f : ∀ i, Fin (n i) → Label (m i)} (hn : Num Γ n) (hf : Given Γ f) :
    Board Γ (fun i => relation (f i)) := by
  apply Board.make hn hn
  have u := (hf.lift n).lift (next n)
  exact (Truth.eq (u.get (j := fun z => z.1.2) (ix Γ n)) (u.get (j := Sigma.snd) (iy Γ n))).iff
    fun _ => (injective _).eq_iff

theorem compare {f g : ∀ i, Fin (n i) → Label (k i * n i)} {u : ∀ i, Maps (n i)}
    (hn : Num Γ n) (hk : Num Γ k) (hf : Given Γ f) (hg : Given Γ g) (hu : Scan.Table Γ u) :
    Board Γ (fun i x y => f i x = act (k i) (u i) (g i y)) := by
  have v := Tuples.expand_word hn hk hu
  have z : Given Γ (fun i y => act (k i) (u i) (g i y)) := by
    apply View.make hn
    obtain ⟨a,b⟩ := readPair ((hg.lift n).get (j := Sigma.snd) (Num.finIndex Γ n))
    exact writePair (push_word ((hk.mul hn).liftFin n) (v.liftFin n) a) b
  apply Board.make hn hn
  have a := ((hf.lift n).lift (next n)).get (j := fun z => z.1.2) (ix Γ n)
  have b := ((z.lift n).lift (next n)).get (j := Sigma.snd) (iy Γ n)
  exact (Truth.eq a b).iff fun _ => (injective _).eq_iff

theorem weighted {f : ∀ i, Fin (n i) → Label (m i)} (hn : Num Γ n) (h : Given Γ f) :
    Records.Given Γ (fun i => rows (f i)) := by
  obtain ⟨a,b⟩ := readPair ((h.lift n).get (j := Sigma.snd) (Num.finIndex Γ n))
  have y : View Γ (fun i j => Weighted.word roster (⟨(f i j).1,(f i j).2,1⟩ :
      Row (m i))) :=
    View.make hn (writePair a (writePair b (Word.const _ (Binary.code 1))))
  apply Word.congr y
  intro i
  simp [Arrays.code,records,rows,List.flatMap_def,List.map_ofFn,Function.comp_def]

end GIE.Lift
