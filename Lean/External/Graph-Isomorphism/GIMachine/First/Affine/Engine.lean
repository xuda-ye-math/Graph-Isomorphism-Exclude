module

public import GIMachine.First.Affine.Data
public import GIReduce.Table.Fixed.Prefix.Service

@[expose] public section

/-!
# Interfaces for the radical preparation

These operations use a fixed input rate and automorphism bound.
The domain, threshold, scale, degree bound and original input size
are readable. Neither the computed radical nor the order witnesses
are machine inputs.
-/

namespace GI.RAM.First.Affine

open Formula GI.Tables GI.Tables.Fixed

variable {a d : ℕ} (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)

structure Data {α : Type} (Γ : Context α) {d : α → ℕ}
    (x : ∀ i, ImageTask (d i) 10) : Prop extends Image.Data Γ x where
  degree : Num Γ d
  measure : Num Γ (fun i => (x i).N)
  scale : Num Γ (fun i => (Scales.mk (d i)).P)

def locator (hd : 5 ≤ d) :=
  Joint.OrderLocator.locate (Prefix.splitRates r a) hd (aut d hd).order

def result (hd : 5 ≤ d) (x : ImageTask d 10) :=
  (Radical.Cost.run (Prefix.splitRates r a) hd (aut d hd).order x).1

structure CentralizerComputer : Prop where
  run : ∀ {α : Type} {Γ : Context α} {d : α → ℕ}
      (hd : ∀ i, 5 ≤ d i) (x : ∀ i, ImageTask (d i) 10)
      (B U K : ∀ i, Node (x i)) (step : ∀ i, Radical.Step (B i) (U i)),
    Data Γ x → Image.Given Γ x B → Image.Given Γ x U → Image.Given Γ x K →
      Image.Given Γ x (fun i =>
        (Radical.Column.locate (locator r aut (hd i)) (step i)).1.centralize (K i))

structure RadicalComputer : Prop where
  run : ∀ {α : Type} {Γ : Context α} {d : α → ℕ}
      (hd : ∀ i, 5 ≤ d i) (x : ∀ i, ImageTask (d i) 10),
    Data Γ x → Word Γ (fun i => profile (result r aut (hd i) (x i)).toState)

end GI.RAM.First.Affine
