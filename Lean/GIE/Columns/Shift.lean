module

public import GIE.Columns.Basis
public import GIE.Columns.Prime

@[expose] public section

/-! # Recovering a single matrix entry by a full-column-rank solve -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

open scoped Matrix

section
variable {v : ℕ} {K : Type} [Field K] (A : Support v) (l : List (Name v))

theorem columns_image :
    ((standard K l.length).coords.gens.map (evaluate K A.family l).mulVecLin) =
      l.map (values K A.family) := by
  change (((List.finRange l.length).map (standard K l.length).basis).map _) = _
  erw [List.map_map]
  conv => rhs; rw [← List.map_get_finRange l,List.map_map]
  apply List.map_congr_left
  intro j _
  erw [Function.comp_apply,Space.unit,Matrix.mulVecLin_apply]
  change (evaluate K A.family l).mulVec (Pi.single j 1) = _
  erw [Matrix.mulVec_single_one]
  rfl

theorem independent_columns {d : ℕ} (h : Chart K A.family l.get d) :
    Function.Injective (evaluate K A.family l).mulVecLin := by
  intro x y eq
  apply Matrix.mulVec_injective_iff_isUnit.mpr h.invertible
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact congrArg (rows K A.family l.get)ᵀ.mulVec eq

theorem shifted_column {d : ℕ} (h : Chart K A.family l.get d) (g : Equiv.Perm (Fin v))
    (j : Fin l.length) :
    (evaluate K A.family l).mulVecLin ((action K A.family l.get g).col j) =
      values K A.family (push g (l.get j)) := by
  ext x
  exact congrArg (fun T => T x j) (h.correct g)

end

variable [∀ i, Fact (p i).Prime] {A : ∀ i, Support (u i)}
  {l : ∀ i, List (Name (u i))} {g : ∀ i, Equiv.Perm (Fin (u i))}
  {a b : ∀ i, Fin (l i).length} {d : α → ℕ}

theorem shift_entry (hp : Num Γ p) (hu : Num Γ u) (ha : Listed Γ A)
    (hl : Written Γ l) (hg : Scan.Table Γ g)
    (h : ∀ i, Chart (ZMod (p i)) (A i).family (l i).get (d i))
    (hi : Num Γ (fun i => (a i).val)) (hj : Num Γ (fun i => (b i).val)) :
    Coeff Γ (fun i => action (ZMod (p i)) (A i).family (l i).get (g i) (a i) (b i)) := by
  let s i := standard (ZMod (p i)) (l i).length
  let t i := (A i).space (ZMod (p i))
  let T i := (evaluate (ZMod (p i)) (A i).family (l i)).mulVecLin
  let x i := (action (ZMod (p i)) (A i).family (l i).get (g i)).col (b i)
  let y i := values (ZMod (p i)) (A i).family (push (g i) ((l i).get (b i)))
  have ht : Word Γ (fun i => Elimination.rows (t i).coords.tests ((s i).coords.gens.map (T i))) :=
    (value_rows hp hu (A := A) ha hl).congr fun i =>
      congrArg (Elimination.rows (t i).coords.tests) (columns_image (A i) (l i)).symm
  have hb := value_word (p := p) (A := A) hp hu ha (push_word hu hg (read_entry hl (j := b) hj))
  have sol := solve_unique (p := p) (V := fun i => Fin (l i).length → ZMod (p i))
    (W := fun i => (A i).family → ZMod (p i)) s t T y x
    (fun i => independent_columns _ _ (h i)) (fun i => shifted_column _ _ (h i) _ _) hp
    hl.count ha.count ht hb
  exact get_coord (V := fun i => Fin (l i).length → ZMod (p i)) (p := p) s x sol (j := a) hi

end GIE.Columns
