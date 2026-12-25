module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Matrix
public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Solve
public import GIMachine.Quartic.Affine.Operators.End

@[expose] public section

/-!
# Independent action in an affine packet

The existing packet provides the prime and the original coordinate
table. Only the two aligned lists of coefficients are supplied by the
caller. The reply is an endomorphism row in the same prime-field
coordinates as the input operators.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Independent

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {N : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (N i).G →* Perm (m i)} {x : ∀ i, Job (N i)}
    (h : Data Γ u x) (C : ∀ i, (N i).Chief) (w : ∀ i, Route (C i).activePerm)
    (left : Word Γ (fun i => Elimination.rows (N i).coords.endomorphisms.tests
      (((C i).independentPairs (w i)).map Prod.fst)))
    (right : Word Γ (fun i => Elimination.rows (N i).coords.endomorphisms.tests
      (((C i).independentPairs (w i)).map Prod.snd)))

include h left right

theorem independent : Word Γ (fun i => Elimination.row (N i).coords.endomorphisms.tests
    ((C i).independentMatrix (w i))) :=
  Intertwiner.solve_word (p := p) (V := fun i => (N i).V)
    (fun i => (N i).coords) (fun i => (C i).independentPairs (w i))
    h.prime h.width h.basis left right

theorem independent_images : Word Γ (fun i => Elimination.rows (N i).coords.tests
    ((N i).coords.gens.map ((C i).independentMatrix (w i)))) :=
  h.endImages _ (h.independent C w left right)

end GI.RAM.First.Quartic.Inflation.Affine.Data
