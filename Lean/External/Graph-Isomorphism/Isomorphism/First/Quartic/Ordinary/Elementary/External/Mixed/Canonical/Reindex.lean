module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Canonical.Lists
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# The matrix units in the reindexed opposite basis
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Standard

open Formula GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite


section

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    {n : ℕ} (c : Basis (Fin n) K W)

theorem matrix_unit (i : Fin (n*n)) (j : Fin n) :
    (rowEndBasis c i).unop (c j) =
      if (finProdFinEquiv.symm i).2 = j then c (finProdFinEquiv.symm i).1 else 0 := by
  rw [rowEndBasis,Basis.map_apply,Basis.reindex_apply]
  exact c.end_apply_apply _ _

end

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ}
    [∀ a, Fact (p a).Prime] {V : α → Type}
    [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (V a))
    (hp : Num Γ p) (hn : Num Γ n)


include hp hn

theorem unit_image (i : ∀ a, Fin (n a * n a)) (j : ∀ a, Fin (n a))
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => Elimination.row (Coordinates.fromBasis (b a)).tests
      ((rowEndBasis (b a) (i a)).unop (b a (j a)))) := by
  let f := fun a => finProdFinEquiv.symm (i a)
  have h₁ : Num Γ (fun a => (f a).1.val) := Atom.Prime.divide hi hn
  have h₂ : Num Γ (fun a => (f a).2.val) :=
    (hi.sub (hn.mul h₁)).congr fun _ => Nat.mod_eq_sub_mul_div.symm
  have v := Nonunit.basis_row b (fun a => (f a).1) hp hn h₁
  have z := Elimination.zero_row (fun a => (Coordinates.fromBasis (b a)).tests)
    (Nonunit.basis_width b hn)
  apply (Word.iteEq h₂ hj v z).congr
  intro a
  simp only [matrix_unit,f,Fin.val_inj]
  split <;> rfl

theorem unit_matrix (i : ∀ a, Fin (n a * n a)) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => Elimination.rows (Coordinates.fromBasis (b a)).tests
      ((Coordinates.fromBasis (b a)).gens.map (rowEndBasis (b a) (i a)).unop)) := by
  have w := unit_image (p := fun z : Σ i, Fin (n i) => p z.1) (V := fun z => V z.1)
    (n := fun z => n z.1) (fun z => b z.1) (hp.liftFin n) (hn.liftFin n)
    (fun z => i z.1) Sigma.snd (hi.liftFin n) (Num.finIndex Γ n)
  exact columns (W := V) b hn (fun a => (Coordinates.fromBasis (b a)).tests)
    (fun a => (rowEndBasis (b a) (i a)).unop) w

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Standard

