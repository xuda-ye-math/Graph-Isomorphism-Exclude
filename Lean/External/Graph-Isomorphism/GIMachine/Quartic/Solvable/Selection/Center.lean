module

public import GIMachine.Quartic.Solvable.Selection.Characters

@[expose] public section

/-!
# Center of the selected layer in the linear image

The character kernels are computed in the frame restricted to the
selected layer. Their generator list is then projected back without
changing its order or performing any additional compression.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open scoped IsMulCommutative
open Subgroup

variable {a d : ∀ i, List (F i).N.G}
    [∀ i, IsMulCommutative ((F i).N.algebra (listGroup (a i)))]
    [∀ i, IsDomain ((F i).N.algebra (listGroup (a i)))]

theorem centerList (ev : Evaluates) (av : Multiplicative.Available)
    (h : Data Γ F) (hs : Gens Γ F d)
    (hd : ∀ i, ⁅listGroup (d i),listGroup (d i)⁆ ≤ listGroup (a i))
    (hc : ∀ i, listGroup (a i) ≤ (F i).N.central (listGroup (d i))) :
    Gens Γ F (fun i => (F i).N.centerList (a i) (d i) (hd i) (hc i)) := by
  let R := fun i => (F i).restrict (d i)
  let A := fun i => (F i).N.algebra (listGroup (a i))
  let χ := fun i => (F i).N.characters (a i) (d i) (hd i) (hc i)
  let : ∀ i, DecidableEq (A i) := fun i => ((F i).N.algebraData (a i)).decEq
  have : ∀ i, Finite (A i) := fun i => (F i).N.finite_algebra _
  have len : Num Γ (fun i => (χ i).length) :=
    hs.count.congr (fun i => ((F i).N.characters_length _ _ _ _).symm)
  have read : ReadList Γ R (fun i => scalar (F i) (a i)) χ := characters ev h hs hd hc
  have result := kernels (H := fun i => (A i)ˣ) (F := R) av (units h a) h.degree
    hs.restricted χ len read
  exact Gens.project (l := d) result

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
