module

public import GIMachine.Quartic.Affine.Nonunit.Embedding
public import GIMachine.Quartic.Affine.Operators.Full
public import GIMachine.Quartic.Affine.Radical.Table

@[expose] public section

/-!
# Recovering the identity and products from structure constants

The regular representation is injective even in a noncommutative
algebra. Solve for the preimage of the identity endomorphism once,
then evaluate left multiplication for each requested product. This
avoids an extra input for the multiplicative identity.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination
open Affine.Radical (table block_word basisTests basis_values)

theorem regular_block {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A]
    [Algebra (ZMod p) A] (b : Basis (Fin n) (ZMod p) A) (i : Fin n) :
    Coeff.finMatrix (GI.FiniteAlgebra.Radical.regular b (b i)).transpose =
      rows (Coordinates.fromBasis b).tests
        ((Coordinates.fromBasis b).gens.map (Algebra.lmul (ZMod p) A (b i))) := by
  change _ = rows (basisTests b) (((List.finRange n).map b).map _)
  simp only [Coeff.finMatrix,Coeff.matrix,Matrix.transpose_apply,
    GI.FiniteAlgebra.Radical.regular_entry,rows,List.map_map,Function.comp_def,basis_values]
  rfl

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]
    {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a))
    (hp : Num Γ p) (hn : Num Γ n) (ht : Word Γ (fun a => table (b a)))

include hn ht in
theorem regular_images [∀ a, FiniteDimensional (ZMod (p a)) (A a)] :
    Word Γ (fun a => rows (Coordinates.fromBasis (b a)).endomorphisms.tests
      ((Coordinates.fromBasis (b a)).gens.map (Algebra.lmul (ZMod (p a)) (A a)))) := by
  let c := fun a => Coordinates.fromBasis (b a)
  let xs := fun a => List.finRange (n a)
  let k := fun a => (xs a).length
  let i := fun z : Σ a, Fin (k a) => (xs z.1).get z.2
  let T := fun a j => Algebra.lmul (ZMod (p a)) (A a) (b a j)
  have len : Num Γ k := hn.congr fun _ => List.length_finRange.symm
  have hi : Num (Γ.bindFin k) (fun z => (i z).val) :=
    (Num.finIndex Γ k).congr fun z => by
      simp only [i,xs,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have hb := block_word (Γ := Γ.bindFin k) (p := fun z => p z.1) (A := fun z => A z.1) (n := fun z => n z.1)
    (fun z => b z.1) (hn.liftFin k) (ht.liftFin k) i hi
  have he := Operators.Full.pack (Γ := Γ.bindFin k)
    (p := fun z => p z.1) (V := fun z => A z.1)
    (fun z => c z.1) (fun z => T z.1 (i z)) ((basis_width b hn).liftFin k)
    (hb.congr fun z => regular_block (b z.1) (i z))
  apply (map_rows (p := p) (V := fun a => Module.End (ZMod (p a)) (A a))
    (I := fun a => Fin (n a)) (l := xs) (cs := fun a => (c a).endomorphisms.tests)
    T len he).congr
  intro a
  rw [show (Coordinates.fromBasis (b a)).gens = (xs a).map (b a) from rfl,List.map_map]
  rfl

include hp hn ht in
set_option maxHeartbeats 450000 in
theorem of_table : Visible Γ b := by
  let _ : ∀ a, Module.Finite (ZMod (p a)) (A a) := fun a => Module.Finite.of_basis (b a)
  let c := fun a => Coordinates.fromBasis (b a)
  let d := fun a => (c a).endomorphisms
  let φ := fun a => Algebra.lmul (ZMod (p a)) (A a)
  let T := fun a => (φ a).toLinearMap
  have hc := basis_width b hn
  have hx := basis_rows b hp hn
  have hi := Operators.Full.identity (p := p) (V := A) c hc hx
  have hd : Num Γ (fun a => (d a).tests.length) := width hi
  have he := regular_images b hn ht
  refine ⟨hp,hn,?_,?_⟩
  · exact pull T d b hp hd hn he (fun _ => Algebra.lmul_injective) (fun _ => 1)
      (hi.congr fun a => congrArg (row (d a).tests) (map_one (φ a)).symm)
  · intro β Δ f inc x y h₁ h₂
    have hT := push (fun z => T (f z)) (fun z => d (f z)) (fun z => b (f z))
      (hp.weaken inc) (hd.weaken inc) (hn.weaken inc) (he.weaken inc) x h₁
    exact Operators.Full.apply_op (p := fun z => p (f z)) (V := fun z => A (f z))
      (fun z => c (f z)) (fun z => φ (f z) (x z))
      (hp.weaken inc) (hc.weaken inc) (hx.weaken inc) hT y h₂

end GI.RAM.Quartic.Nonunit
