module

public import GIMachine.Quartic.Affine.Factor.Base
public import GIMachine.Quartic.Affine.Twisted.Power
public import GIMachine.Quartic.Affine.Radical.Series

@[expose] public section

/-!
# Polynomial arithmetic in the supplied field basis

A product coefficient is a convolution over the input field. Its
coordinate sums use only the prime-field adder. Degree bounds apply
before removing any leading zero rows.
-/

noncomputable section

namespace GI.RAM.Quartic.Factor

open Module Polynomial GI.FiniteAlgebra Formula Elimination Nonunit First.Image

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    {f g : ∀ a, (L a)[X]} {x : ∀ a, L a} {n : α → ℕ}

set_option maxHeartbeats 450000 in
theorem field_sum (v : Visible Γ b) (hn : Num Γ n) (y : ∀ a, Fin (n a) → L a)
    (hy : Word (Γ.bindFin n) (fun z =>
      row (Coordinates.fromBasis (b z.1)).tests (y z.1 z.2))) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (∑ i, y a i)) := by
  let c := fun a => (Coordinates.fromBasis (b a)).tests
  let k := fun a => (c a).length
  let m := fun z : Σ a, Fin (k a) => n z.1
  let Δ := (Γ.bindFin k).bindFin m
  apply write_row v.width
  have hw : Word Δ (fun z => row (c z.1.1) (y z.1.1 z.2)) := by
    apply hy.pull (Δ := Δ) (fun z => ⟨z.1.1,z.2⟩)
      (fun t => match t with | none => none | some s => some (some s))
    rintro (_|_) _ <;> rfl
  have h := value_at (p := fun z : Σ a, Fin (m a) => p z.1.1)
    (V := fun z => L z.1.1) (cs := fun z => c z.1.1)
    (x := fun z => y z.1.1 z.2) hw (j := fun z => z.1.2)
    ((Num.finIndex Γ k).liftFin m)
  apply (Coeff.sum (v.prime.liftFin k) (hn.liftFin k)
    (x := fun z i => (c z.1).get z.2 (y z.1 i)) h).congr
  intro z
  rw [map_sum]

namespace Written

theorem zero (v : Visible Γ b) : Written Γ b (fun _ => 0) := by
  apply of_degree ((Num.const Γ 0).congr fun _ => natDegree_zero.symm)
  intro β Δ π inc j _
  exact (v.weaken inc).zero.congr fun _ => by rw [coeff_zero]

theorem monomial (v : Visible Γ b) (hn : Num Γ n)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a))) :
    Written Γ b (fun a => C (x a) * X ^ n a) := by
  refine of_bound hn (fun _ => (natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)) ?_
  intro β Δ π inc j hj
  apply (Word.iteEq hj (hn.weaken inc) (hx.weaken inc) (v.zero.weaken inc)).congr
  intro z
  rw [coeff_C_mul_X_pow]
  split <;> rfl

theorem constant (v : Visible Γ b)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a))) :
    Written Γ b (fun a => C (x a)) :=
  (monomial v (Num.const Γ 0) hx).congr fun _ => by rw [pow_zero,mul_one]

theorem variable_pow (v : Visible Γ b) (hn : Num Γ n) :
    Written Γ b (fun a => X ^ n a) :=
  (monomial v hn v.one).congr fun _ => by rw [map_one,one_mul]

theorem add (hf : Written Γ b f) (hg : Written Γ b g) (v : Visible Γ b) :
    Written Γ b (fun a => f a + g a) := by
  refine of_bound (hf.degree.add hg.degree) (fun _ => (natDegree_add_le _ _).trans
    (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))) ?_
  intro β Δ π inc j hj
  let w := v.weaken inc
  apply (w.add _ _ ((hf.weaken inc).coeff w hj) ((hg.weaken inc).coeff w hj)).congr
  intro z
  rw [coeff_add]

theorem sub (hf : Written Γ b f) (hg : Written Γ b g) (v : Visible Γ b) :
    Written Γ b (fun a => f a - g a) := by
  refine of_bound (hf.degree.add hg.degree) (fun _ => (natDegree_sub_le _ _).trans
    (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))) ?_
  intro β Δ π inc j hj
  let w := v.weaken inc
  apply (sub_row w.prime ((hf.weaken inc).coeff w hj) ((hg.weaken inc).coeff w hj)).congr
  intro z
  rw [coeff_sub]

theorem product_coeff (hf : Written Γ b f) (hg : Written Γ b g) (v : Visible Γ b)
    (hn : Num Γ n) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests ((f a * g a).coeff (n a))) := by
  let m := fun a => n a + 1
  have hi := Num.finIndex Γ m
  have w := v.liftFin m
  have ha := (hf.liftFin m).coeff w hi
  have hb := (hg.liftFin m).coeff w ((hn.liftFin m).sub hi)
  apply (field_sum v (hn.add (Num.const _ 1))
    (fun a i => (f a).coeff i.val * (g a).coeff (n a - i.val))
    (w.mul _ _ ha hb)).congr
  intro a
  rw [Affine.Radical.convolution]

theorem mul (hf : Written Γ b f) (hg : Written Γ b g) (v : Visible Γ b) :
    Written Γ b (fun a => f a * g a) := by
  refine of_bound (hf.degree.add hg.degree) (fun _ => natDegree_mul_le) ?_
  intro β Δ π inc j hj
  exact (hf.weaken inc).product_coeff (hg.weaken inc) (v.weaken inc) hj

end Written
end GI.RAM.Quartic.Factor
