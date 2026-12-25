module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Grid

@[expose] public section

/-!
# Bounding both table loops by the width of one returned entry
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {A : α → Board}
    {I J : ∀ i, Finset (A i).X} {l : ∀ i, List (Finset (A i).X)}

def space (n b : ℕ) := n + 1 + (2*b + 1)*n

theorem space_num {n b : α → ℕ} (hn : Num Γ n) (hb : Num Γ b) :
    Num Γ (fun i => space (n i) (b i)) :=
  (hn.add (Num.const _ 1)).add ((((Num.const _ 2).mul hb).add (Num.const _ 1)).mul hn)

private theorem data_size {X : Type} (xs : List X) (f : X → Bits)
    (b : ℕ) (h : ∀ y, (f y).length ≤ b) :
    ((xs.map f).flatMap wrap).length ≤ (2*b+1)*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x
    simp only [List.map_cons,List.flatMap_cons,List.length_append,wrap,Codec.nat_length,
      List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem row_size (B : Board) (u : Axis B → Bits) (b : ℕ) (h : ∀ I, (u I).length ≤ b) :
    (row B u).length ≤ space B.all.length b := by
  simp only [row,List.map_id_fun,id_eq,receipts,List.length_append,Codec.nat_length,List.length_map]
  exact Nat.add_le_add_left (data_size B.all u b h) _

theorem grid_size (B : Board) (u : Data B) (b : ℕ) (h : ∀ I J, (u I J).length ≤ b) :
    (grid B u).length ≤ space B.all.length (space B.all.length b) :=
  row_size B _ _ (fun I => row_size B _ _ (h I))

theorem Full.pull (h : Full Γ A) (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (r j) i = Γ.val j (e i)) :
    Full Δ (A ∘ e) :=
  ⟨Archive.Visible.pull (Δ := Δ) (f := fun i => (A i).code)
    (l := fun i => (A i).all) h.entries e r he⟩

theorem Full.count (h : Full Γ A) : Num Γ (fun i => (A i).all.length) :=
  Archive.Visible.count (f := fun i => (A i).code) (l := fun i => (A i).all) h.entries

theorem cycle (w : α → ℕ → Bits) {m b : α → ℕ}
    (count : Num Γ m) (bound : Num Γ b) (start : Word Γ (fun i => w i 0))
    (small : ∀ i k, (w i (k+1)).length ≤ b i)
    (step : ∀ {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key),
      (∀ j i, Δ.val (r j) i = Γ.val j (e i)) → ∀ t : β → ℕ,
      Word Δ (fun i => w (e i) (t i)) → Word Δ (fun i => w (e i) (t i + 1))) :
    Word Γ (fun i => w i (m i)) := by
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have next := step (Δ := Δ) Prod.fst some (fun _ _ => rfl) Prod.snd (Word.input Δ none)
  refine Word.iterate (v := w) start count next (start.length.add bound) ?_
  intro i k _
  cases k with
  | zero => exact Nat.le_add_right _ _
  | succ k => exact (small i k).trans (Nat.le_add_left _ _)

theorem loop (all : Full Γ A) (f : ∀ i, ℕ → Data (A i))
    {m b : α → ℕ} (count : Num Γ m) (bound : Num Γ b)
    (initial : Read Γ A (fun i => f i 0))
    (small : ∀ i k I J, (f i (k+1) I J).length ≤ b i)
    (step : ∀ {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key),
      (∀ j i, Δ.val (r j) i = Γ.val j (e i)) → ∀ t : β → ℕ,
      Read Δ (A ∘ e) (fun i => f (e i) (t i)) →
      Read Δ (A ∘ e) (fun i => f (e i) (t i + 1))) :
    Read Γ A (fun i => f i (m i)) := by
  have hn := Full.count all
  have cap := space_num hn (space_num hn bound)
  refine lookup (f := fun i => f i (m i)) all ?_
  refine cycle (fun i k => grid (A i) (f i k)) count cap
    (store all (f := fun i => f i 0) initial)
    (fun i k => grid_size (A i) (f i (k+1)) (b i) (small i k)) ?_
  intro β Δ e r he t old
  have g := all.pull (Δ := Δ) e r he
  have got := lookup g (f := fun z => f (e z) (t z)) old
  exact store g (f := fun z => f (e z) (t z + 1)) (step (Δ := Δ) e r he t got)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
