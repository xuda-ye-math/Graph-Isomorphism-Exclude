module

public import GIE.Columns.Array
public import GIMachine.Quartic.Affine.Operators.Eval

@[expose] public section

/-! # Identity frames and independent linear systems -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

variable [∀ i, Fact (p i).Prime]
  {V W : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
  (s : ∀ i, Space (ZMod (p i)) (V i))

theorem get_coord (x : ∀ i, V i)
    (h : Word Γ (fun i => Elimination.row (s i).coords.tests (x i)))
    {j : ∀ i, Fin (s i).n} (hj : Num Γ (fun i => (j i).val)) :
    Coeff Γ (fun i => (s i).encode (x i) (j i)) := by
  have r := Coeff.get (p := p) (cs := fun i => (s i).coords.tests)
    (v := fun i c => c (x i)) (j := fun i => Fin.cast (s i).width.symm (j i)) h hj
  apply r.congr
  intro i
  rw [← Space.coord]
  congr 1
  simp [Space.coords,Coordinates.fromBasis]
  rfl

theorem identity_rows (hp : Num Γ p) (hn : Num Γ (fun i => (s i).n)) :
    Word Γ (fun i => Elimination.rows (s i).coords.tests (s i).coords.gens) := by
  let n i := (s i).n
  let m := fun z : Σ i, Fin (n i) => n z.1
  apply write_basis (V := V) (p := p) s (fun i => (s i).basis) hn
  have k := (hp.liftFin n).liftFin m
  have test := bit_eq_num (Num.finIndex (Γ.bindFin n) m) ((Num.finIndex Γ n).liftFin m)
  apply (Coeff.iteEq test (Num.const _ 1) (Coeff.one k) (Coeff.zero _ _)).congr
  intro i
  rw [Space.unit,LinearEquiv.apply_symm_apply,Pi.single_apply]
  simp only [bit_eq,Fin.val_inj]

theorem solve_unique (t : ∀ i, Space (ZMod (p i)) (W i))
    (T : ∀ i, V i →ₗ[ZMod (p i)] W i) (b : ∀ i, W i) (x : ∀ i, V i)
    (inj : ∀ i, Function.Injective (T i)) (eq : ∀ i, T i (x i) = b i)
    (hp : Num Γ p) (hn : Num Γ (fun i => (s i).n)) (hm : Num Γ (fun i => (t i).n))
    (ht : Word Γ (fun i => Elimination.rows (t i).coords.tests ((s i).coords.gens.map (T i))))
    (hb : Word Γ (fun i => Elimination.row (t i).coords.tests (b i))) :
    Word Γ (fun i => Elimination.row (s i).coords.tests (x i)) := by
  have w := Elimination.solve (fun i => (s i).coords) (fun i => (t i).coords)
    T b hp (hn.congr fun i => (s i).width.symm) (hm.congr fun i => (t i).width.symm)
    (identity_rows s hp hn) ht hb
  apply Operators.strip
  apply w.congr
  intro i
  congr 1
  cases h : (s i).coords.solve (t i).coords (T i) (b i) with
  | none => exact False.elim ((s i).coords.solve_none _ _ _ h _ (eq i))
  | some y => exact congrArg some (inj i (((s i).coords.solve_some _ _ _ h).trans (eq i).symm))

end GIE.Columns
