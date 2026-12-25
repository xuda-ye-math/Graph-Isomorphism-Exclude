module

public import GIE.Occurrences.Lookup
public import GIE.Labels.Program
public import GIMachine.First.Image.Extract

@[expose] public section

/-! # The within-class generators are selected by an explicit test -/

noncomputable section
namespace GIE.Occurrences

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GIE.Arrays GIE.Machine GIE.Closure Equiv

variable {X : α → Type} {f g : ∀ i, Fin (n i) → X i}

open GI.RAM.Quartic.Aligned.Common (plain plain_list)
open GI.RAM.First.Quartic.Inflation.Affine.ShortDomain (swaps)

theorem sieve {l : ∀ i, List (Maps (n i))} (p : ∀ i, Maps (n i) → Bool)
    (hn : Num Γ n) (hl : PermList Γ l)
    (b : Truth (Γ.bindFin fun i => (l i).length)
      (fun z => p z.1 ((l z.1).get z.2) = true)) :
    PermList Γ (fun i => (l i).filter (p i)) := by
  apply Word.congr (Atom.Probe.filter (fun i => plain (n i))
    l p hn (Labels.plain_visible hl) b)
  intro i
  exact congrArg (Codec.permutation _).list.put (plain_list ..)

def Palette (Γ : Context α) {n : α → ℕ} (c : ∀ i, Fin (n i) → ℕ) :=
  View Γ (fun i j => Codec.nat.put (c i j))

variable {c : ∀ i, Fin (n i) → ℕ}

theorem Palette.get (p : Palette Γ c) {j : ∀ i, Fin (n i)} (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => c i (j i)) := (View.get p (j := j) hj).headField.congr
      fun i => by simpa using field_zero (c i (j i)) []

theorem Palette.lift (p : Palette Γ c) (d : α → ℕ) :
    Palette (Γ.bindFin d) (fun z => c z.1) := View.lift p d

theorem keeps {g : ∀ i, Maps (n i)} (hn : Num Γ n) (p : Palette Γ c)
    (a : Scan.Table Γ g) : Truth Γ (fun i => Tables.preserves (c i) (g i) = true) := by
  have k := Num.finIndex Γ n
  have x := (a.liftFin n).apply (j := Sigma.snd) k
  have q := p.lift n
  have b := Truth.num (q.get (j := fun z => g z.1 z.2) x) (q.get (j := Sigma.snd) k)
  exact (Truth.all hn (F := fun i j => c i (g i j) = c i j) b).iff
    fun i => by simp [Tables.preserves]

theorem color_word (hn : Num Γ n) (p : Palette Γ c) :
    PermList Γ (fun i => Tables.colorSwaps (c i)) := by
  let d i := (Tables.swaps (n i)).length
  have w := swaps hn
  exact sieve (fun i => Tables.preserves (c i)) hn w
    (keeps (hn.liftFin d) (p.lift d)
      ((w.liftFin d).get (hn.liftFin d) (i := Sigma.snd) (Num.finIndex Γ d)))

theorem kernel_word (hn : Num Γ n) (ht : Num Γ m) (h : Board Γ (fun i => relation (f i))) :
    PermList Γ (fun i => localSwaps (f i) (m i)) :=
  color_word hn (c := fun i => color (f i) (m i)) (View.make hn (colors_num hn ht h).put)

end GIE.Occurrences
