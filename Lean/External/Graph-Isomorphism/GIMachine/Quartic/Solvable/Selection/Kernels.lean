module

public import GIMachine.Quartic.Solvable.Selection.Kernel

@[expose] public section

/-!
# Intersecting a family of character kernels

The definition folds the characters from right to left. At time j the
loop holds the compressed generators for precisely the final j entries.
No intermediate subgroup changes the faithful degree.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

private def suffix {A : Type} (xs : List A) (j : ℕ) := (xs.reverse.take j).reverse

private def fromRight {A : Type} (xs : List A) (j : Fin xs.length) : Fin xs.length :=
  ⟨xs.length - 1 - j.val,by omega⟩

private theorem suffix_next {A : Type} (xs : List A) (j : Fin xs.length) :
    suffix xs (j.val+1) = xs.get (fromRight xs j) :: suffix xs j.val := by
  have hj : j.val < xs.reverse.length := by rw [List.length_reverse]; exact j.isLt
  simp only [suffix,fromRight,List.take_succ_eq_append_getElem hj,List.reverse_append,
    List.reverse_singleton,List.singleton_append,List.getElem_reverse,List.get_eq_getElem]

variable {H : α → Type} [∀ i, CommGroup (H i)] [∀ i, DecidableEq (H i)]
    [∀ i, Finite (H i)] [∀ i, IsCyclic (H i)] {encode : ∀ i, H i → Bits}

def ReadList (Γ : Context α) (F : α → Frame) {C : α → Type} [∀ i, Group (C i)]
    (enc : ∀ i, C i → Bits) (xs : ∀ i, List ((F i).N.G →* C i)) :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ z, Fin (xs (e z)).length, Num Δ (fun z => (j z).val) →
      Reads Δ (fun z => F (e z)) (fun z => enc (e z)) (fun z => (xs (e z)).get (j z))


section

variable {J : Type} [CommGroup J] [DecidableEq J] (B : Frame)
    (xs : List (B.N.G →* J))

private def acc (j : ℕ) := B.N.kernels (suffix xs j)

private theorem acc_zero : acc B xs 0 = B.N.compact B.N.gens := by
  simp only [acc,suffix,List.take_zero,List.reverse_nil,Dispatch.Frame.kernels]

private theorem acc_next (j : Fin xs.length) :
    acc B xs (j.val+1) = B.N.impose (acc B xs j.val) (xs.get (fromRight xs j)) := by
  rw [acc,suffix_next,Dispatch.Frame.kernels]
  rfl

private theorem acc_last : acc B xs xs.length = B.N.kernels xs := by
  rw [acc,suffix,List.take_of_length_le (by rw [List.length_reverse]),List.reverse_reverse]

private theorem acc_bound (j : ℕ) :
    (acc B xs j).length ≤ B.n * B.n := by
  rw [← B.size,← Nat.card_eq_fintype_card]
  exact B.N.kernels_length _

end

attribute [local irreducible] acc

private theorem advance (av : Multiplicative.Available) (D : Multiplicative.Data Γ H encode)
    (hn : Num Γ (fun i => (F i).n))
    (xs : ∀ i, List ((F i).N.G →* H i)) (hl : Num Γ (fun i => (xs i).length))
    (hr : ReadList Γ F encode xs)
    {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (j : ∀ z, Fin (xs (e z)).length) (hj : Num Δ (fun z => (j z).val))
    (old : Gens Δ (fun z => F (e z))
      (fun z => acc (F (e z)) (xs (e z)) (j z).val)) :
    Gens Δ (fun z => F (e z)) (fun z => acc (F (e z)) (xs (e z)) ((j z).val+1)) := by
  let idx := fun z => fromRight (xs (e z)) (j z)
  have hidx : Num Δ (fun z => (idx z).val) := ((hl.weaken inc).sub (Num.const _ 1)).sub hj
  have next := impose (F := fun z => F (e z)) av (D.weaken inc) (hn.weaken inc) old
    (fun z => (xs (e z)).get (idx z)) (hr inc idx hidx)
  apply Word.congr next
  intro z
  simp only [acc_next,idx]

theorem kernels (av : Multiplicative.Available) (D : Multiplicative.Data Γ H encode)
    (hn : Num Γ (fun i => (F i).n)) (hs : Gens Γ F (fun i => (F i).N.gens))
    (xs : ∀ i, List ((F i).N.G →* H i)) (hl : Num Γ (fun i => (xs i).length))
    (hr : ReadList Γ F encode xs) :
    Gens Γ F (fun i => (F i).N.kernels (xs i)) := by
  let n := fun i => (xs i).length
  let w := fun i j => (F i).groupWord (acc (F i) (xs i) j)
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  let inc : Inclusion Γ Δ Sigma.fst := ⟨fun i => some (some i),fun _ _ => rfl⟩
  have start : Word Γ (fun i => w i 0) := by
    apply Word.congr (hs.compact hn)
    intro i
    simp only [w,acc_zero,Frame.groupWord]
  have step : Word Δ (fun z => w z.1 (z.2.val+1)) :=
    advance av D hn xs hl hr inc Sigma.snd
      ((Num.finIndex Γ n).pull id some (fun _ _ => rfl)) (Word.input Δ none)
  apply Word.congr (Word.iterateFin (v := w) start hl step
    (Atom.Probe.space_num hn (hn.mul hn)) ?_)
  · intro i
    simp only [w,acc_last,Frame.groupWord]
  · intro i j _
    apply Atom.Probe.list_size
    rw [List.length_map]
    exact acc_bound _ _ _

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
