module

public import GIReduce.LogSquared.Coordinates.PreviousBall
public import GIReduce.Algebra.Finite.ExtensionRows.Tower

@[expose] public section

/-! # Enumerate the two letters in the given row order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

namespace Peel
open scoped commutatorElement
open GI.LogSquared.Classical

open GI.FiniteAlgebra

variable {G : Type} [Group G] [DecidableEq G] (s : List G)

def pair (i : Fin (s.length * s.length)) : G × G :=
  (s.get (finProdFinEquiv.symm i).1,s.get (finProdFinEquiv.symm i).2)

omit [Group G] [DecidableEq G] in
theorem square : List.ofFn (pair s) = s.product s := by
  have eq {n : ℕ} (f : Fin n → G) :
      List.ofFn (fun i : Fin (n*n) => (f (finProdFinEquiv.symm i).1,
        f (finProdFinEquiv.symm i).2)) = (List.ofFn f).product (List.ofFn f) := by
    rw [List.ofFn_eq_map,ExtensionRows.pairs]
    simp only [Equiv.symm_apply_apply,List.ofFn_eq_map,List.product,List.flatMap_map,List.map_map,
      Function.comp_def]
  exact (eq s.get).trans (by rw [List.ofFn_get])

theorem findPair (hs : ∀ x, x ∈ s) {n : ℕ} {g : G} (h : g ∈ ball s (n+1)) :
    (List.ofFn (pair s)).find? (test s n g) = some (pick s n g) := by
  rw [square]
  exact found s hs h

end Peel

end GI.LogSquared.Coordinates.Native
end
