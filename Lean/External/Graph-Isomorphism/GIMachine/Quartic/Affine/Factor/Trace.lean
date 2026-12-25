module

public import GIMachine.Quartic.Affine.Factor.Gcd

@[expose] public section

/-!
# Deterministic trace tests in polynomial coordinates

Every Frobenius step raises the previous remainder to the input
prime and reduces again. The stored state stays below the modulus
degree. The scalar test uses a prime-field residue times the unit.
-/

noncomputable section

namespace GI.RAM.Quartic.Factor

open Module Polynomial GI.FiniteAlgebra Formula Elimination Nonunit First.Image

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    {f g : ∀ a, (L a)[X]} {x : ∀ a, L a} {n : α → ℕ}

namespace Written

theorem trace (hf : Written Γ b f) (hw : Written Γ b g) (v : Visible Γ b)
    (hd : ∀ a, (f a).natDegree ≠ 0) (hn : Num Γ n) :
    Written Γ b (fun a => traceMod (p a) (f a) (g a) (n a)) := by
  let state := fun a i => code (b a) (traceMod (p a) (f a) (g a) i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => state z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have w := v.weaken inc
  have init : Word Γ (fun a => state a 0) := (Written.zero v).word
  have old : Written Δ (fun z => b z.1)
      (fun z => traceMod (p z.1) (f z.1) (g z.1) z.2) := Word.input Δ none
  have step : Word Δ (fun z => state z.1 (z.2 + 1)) :=
    (((hw.weaken inc).add (old.power w w.prime) w).mod (hf.weaken inc) w).word
  apply Word.iterate (v := state) init hn step
    (capacity_num v.prime (hf.degree.add (Num.const _ 1)) v.size)
  exact fun a i _ => code_length (b a) _ (traceMod_small _ (hd a) (g a) i).le

theorem scalar (v : Visible Γ b) (hn : Num Γ n) :
    Written Γ b (fun a => C (algebraMap (ZMod (p a)) (L a) (n a))) := by
  apply constant v
  apply (scale_row v.prime (Coeff.cast hn v.prime) v.one).congr
  intro a
  rw [Algebra.smul_def,mul_one]

variable [∀ a, DecidableEq (L a)]

theorem trial (hf : Written Γ b f) (v : Visible Γ b)
    (i : ∀ a, Fin (e a)) (j : ∀ a, Fin (f a).natDegree) {k c : α → ℕ}
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val))
    (hk : Num Γ k) (hc : Num Γ c) :
    Written Γ b (fun a => EuclideanDomain.gcd (f a)
      (traceTest (f a) (C (b a (i a)) * X ^ (j a).val) (k a) (c a : ZMod (p a)))) := by
  have hw := monomial v hj (v.entry i hi)
  have hd : ∀ a, (f a).natDegree ≠ 0 := fun a => (Fin.pos (j a)).ne'
  exact hf.gcd ((hf.trace hw v hd hk).sub (scalar v hc) v) v

end Written
end GI.RAM.Quartic.Factor
