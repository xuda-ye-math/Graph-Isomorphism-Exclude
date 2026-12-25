module

public import Isomorphism.LogSquared.AlphabetRAM.Law
public import Isomorphism.LogSquared.AlphabetRAM.FiniteTest
public import Isomorphism.LogSquared.AlphabetRAM.Permutation

@[expose] public section

/-! # Reading a multiplication table and a specified map of fixed order -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


namespace Fixed
open GI.LogSquared.Alphabet.Elements

variable {r : ℕ}

def place (h : Nat.card c.denote = r) : Fin r ≃ Fin (reps c).length :=
  finCongr ((Elements.size c).trans h).symm

def book (h : Nat.card c.denote = r) : Fin r ≃ c.denote := (place c h).trans (index c)

theorem shift (h : Nat.card c.denote = r) (j : Fin r) :
    (place c h j).val = j.val := rfl

theorem unshift (h : Nat.card c.denote = r) (x : c.denote) :
    ((book c h).symm x).val = ((index c).symm x).val := rfl

variable {α β : Type} {Γ : Context α} {Δ : Context β} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}

variable (sizeU : ∀ i, Nat.card (u i).denote = r)

theorem expose (x : Explicit.Wire.Given Γ u) (sizeU : ∀ i, Nat.card (u i).denote = r) :
    PermList Γ (fun i => (reps (u i)).map (u i).group.subtype) :=
  Elements.read x (Num.const _ r) (fun i => (sizeU i).le)

theorem products (x : Explicit.Wire.Given Γ u) :
    Known Γ (fun i => law (book (u i) (sizeU i))) := by
  apply function
  intro j
  apply function
  intro k
  apply number
  have s := expose x sizeU
  let g := fun i t => (reps (u i)).get (place (u i) (sizeU i) t)
  have a (t : Fin r) : Scan.Table Γ (fun i => (u i).group.subtype (g i t)) :=
    atIndex x s (fun i => place (u i) (sizeU i) t) (Num.const _ t.val)
  have m : Scan.Table Γ (fun i => (u i).group.subtype (g i j * g i k)) :=
    (a j).mul (a k) x.degree
  apply (position x s (fun i => g i j * g i k) m).congr
  intro i
  rw [map_mul]
  rfl

theorem mapping (sizeV : ∀ i, Nat.card (v i).denote = r)
    (a : ∀ i, Arrow (u i) (v i)) (h : Word Γ (fun i => (a i).F.input)) :
    Known Γ (fun i => row (book (u i) (sizeU i)) (book (v i) (sizeV i)) (a i).iso) := by
  apply function
  intro j
  apply number
  have p := Morphism.parse (fun i => (a i).F) h
  exact entry a h (expose p.source sizeU) (expose p.target sizeV)
    (fun i => place (u i) (sizeU i) j) (Num.const _ j.val)

end Fixed

end GI.LogSquared.Alphabet
end
