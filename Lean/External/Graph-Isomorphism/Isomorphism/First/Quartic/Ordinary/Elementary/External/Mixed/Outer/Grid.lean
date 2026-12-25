module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Index

@[expose] public section

/-!
# A random-access table over every ordered pair of masks
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {A : α → Board}
    {I J : ∀ i, Finset (A i).X} {l : ∀ i, List (Finset (A i).X)}

abbrev Axis (B : Board) := Finset B.X
abbrev Data (B : Board) := Axis B → Axis B → Bits

def row (B : Board) (f : Axis B → Bits) := receipts ((B.all.map f).map id)

def grid (B : Board) (f : Data B) := row B (fun I => row B (f I))

def Read (Γ : Context α) (A : α → Board) (f : ∀ i, Data (A i)) : Prop :=
  ∀ ⦃β : Type⦄ ⦃Δ : Context β⦄ (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (r j) i = Γ.val j (e i)) →
    ∀ I J : ∀ i, Axis (A (e i)), Shown Δ (A ∘ e) I → Shown Δ (A ∘ e) J →
    Word Δ (fun i => f (e i) (I i) (J i))

structure Full (Γ : Context α) (A : α → Board) : Prop where
  entries : Roster Γ A (fun i => (A i).all)

variable {f : ∀ i, Data (A i)}

theorem Read.pull (h : Read Γ A f) (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (r j) i = Γ.val j (e i)) :
    Read Δ (A ∘ e) (fun i => f (e i)) := by
  intro γ Θ g s hs
  exact h (Δ := Θ) (e ∘ g) (s ∘ r) (fun j i => (hs (r j) i).trans (he j (g i)))

theorem fetch (all : Full Γ A) {u : ∀ i, Axis (A i) → Bits}
    (w : Word Γ (fun i => row (A i) (u i))) (v : Shown Γ A I) :
    Word Γ (fun i => u i (I i)) := by
  have l : Archive.Visible Γ u (fun i => (A i).all) := w
  exact (l.get (fun i => Catalogue.index (A i) (I i)) (Catalogue.slot all.entries v)).congr
    fun i => congrArg (u i) (Catalogue.atIndex (A i) (I i))

theorem lookup (all : Full Γ A) (w : Word Γ (fun i => grid (A i) (f i))) :
    Read Γ A f := by
  intro β Δ e r he I J hi hj
  have l : Full Δ (A ∘ e) := ⟨Archive.Visible.pull (Δ := Δ) all.entries e r he⟩
  have w₁ := fetch l (u := fun i P => row (A (e i)) (f (e i) P)) (w.pull e r he) hi
  exact fetch l (u := fun i => f (e i) (I i)) w₁ hj

theorem store (all : Full Γ A) (h : Read Γ A f) :
    Word Γ (fun i => grid (A i) (f i)) := by
  let n := fun i => (A i).all.length
  let m := fun z : Σ i, Fin (n i) => n z.1
  have size := Archive.Visible.count all.entries
  have entry : Shown (Γ.bindFin n) (A ∘ Sigma.fst) (fun z => (A z.1).all.get z.2) :=
    Archive.Visible.entries all.entries
  apply Archive.visible (f := fun i P => row (A i) (f i P))
    (l := fun i => (A i).all) size
  apply Archive.visible (Γ := Γ.bindFin n) (X := fun z => Axis (A z.1))
    (f := fun z => f z.1 ((A z.1).all.get z.2))
    (l := fun z => (A z.1).all) (size.liftFin n)
  exact h (Δ := (Γ.bindFin n).bindFin m) (fun z => z.1.1) (fun j => some (some j))
    (fun _ _ => rfl) (fun z => (A z.1.1).all.get z.1.2) (fun z => (A z.1.1).all.get z.2)
    (entry.liftFin m) (Archive.Visible.entries (Archive.Visible.liftFin all.entries n))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
