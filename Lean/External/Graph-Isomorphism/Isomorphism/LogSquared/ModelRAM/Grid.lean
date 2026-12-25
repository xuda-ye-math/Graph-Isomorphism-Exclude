module

public import Isomorphism.LogSquared.ModelRAM.Accumulate

@[expose] public section

/-! # Numbered vectors and square matrix rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

def Line (Γ : Formula.Context α) (u : α → Format) (m : α → ℕ)
    (v : ∀ i, Fin (m i) → (u i).K) :=
  Word Γ (fun i => packRow (u i).pack (v i))

def Grid (Γ : Formula.Context α) (u : α → Format) (m : α → ℕ)
    (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (u i).K) :=
  Word Γ (fun i => (u i).matrix (A i))

open GI.RAM.First.Quartic.LabelScheme (bit_forall bit_exists)
variable {u : α → Format} {m : α → ℕ}
    {v w : ∀ i, Fin (m i) → (u i).K}
    {A B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (u i).K}

theorem Space.lift (s : Space Γ u m) (n : α → ℕ) :
    Space (Γ.bindFin n) (fun z => u z.1) (fun z => m z.1) :=
  ⟨s.field.lift n,s.dim.liftFin n,s.count.liftFin n⟩

theorem Line.lift (h : Line Γ u m v) (n : α → ℕ) :
    Line (Γ.bindFin n) (fun z => u z.1) (fun z => m z.1) (fun z => v z.1) :=
  Word.liftFin h n

theorem Grid.lift (h : Grid Γ u m A) (n : α → ℕ) :
    Grid (Γ.bindFin n) (fun z => u z.1) (fun z => m z.1) (fun z => A z.1) :=
  Word.liftFin h n

theorem Line.get (h : Line Γ u m v) (j : ∀ i, Fin (m i)) (hj : Num Γ (fun i => (j i).val)) :
    Scalar Γ u (fun i => v i (j i)) :=
  read_row (f := fun i => (u i).pack) (v := v) h j hj

theorem Grid.get (h : Grid Γ u m A) (j : ∀ i, Fin (m i)) (hj : Num Γ (fun i => (j i).val)) :
    Line Γ u m (fun i => A i (j i)) :=
  read_row (f := fun i => packRow (m := m i) (u i).pack) (v := fun i j => A i j) h j hj

theorem Line.entries (h : Line Γ u m v) :
    Scalar (Γ.bindFin m) (fun z => u z.1) (fun z => v z.1 z.2) :=
  (h.lift m).get Sigma.snd (Num.finIndex Γ m)

theorem Grid.rows (h : Grid Γ u m A) :
    Line (Γ.bindFin m) (fun z => u z.1) (fun z => m z.1) (fun z => A z.1 z.2) :=
  (h.lift m).get Sigma.snd (Num.finIndex Γ m)

end GI.LogSquared.Wide.Wire.ModelPlay
end
