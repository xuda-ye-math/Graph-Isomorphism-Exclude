module

public import GIMachine.Quartic.Affine.Factor.Euclid
public import GIMachine.Quartic.Affine.Polynomial.Result

@[expose] public section

/-!
# Bounded Euclidean gcd on the register machine

Both live polynomials fit into the original degree sum. The first zero
test freezes the state, so the same loop bound works for every input.
-/

noncomputable section

namespace GI.RAM.Quartic.Factor

open Module Polynomial GI.FiniteAlgebra Formula Elimination Nonunit First.Image

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    {f g : ∀ a, (L a)[X]} {x : ∀ a, L a} {n : α → ℕ}

variable [∀ a, DecidableEq (L a)]

namespace Euclid

theorem step (v : Visible Γ b) (z : ∀ a, (L a)[X] × (L a)[X])
    (h : Word Γ (fun a => Division.wire (b a) (z a))) :
    Word Γ (fun a => Division.wire (b a) (advance (z a))) := by
  obtain ⟨hl,hr⟩ := Division.read z h
  have hs := First.Labels.writePair (hr.mod hl v).word hl.word
  apply (Word.iteEq (hl.test_zero v) (Num.const _ 1) h hs).congr
  intro a
  simp only [advance,bit_eq]
  split <;> rfl

theorem size {q k : ℕ} [Fact q.Prime] {K : Type} [Field K] [DecidableEq K]
    [Algebra (ZMod q) K] (B : Basis (Fin k) (ZMod q) K) (P Q : K[X]) (i : ℕ) :
    (Division.wire B (state P Q i)).length ≤ Division.room q k (P.natDegree + Q.natDegree) := by
  obtain ⟨_,hl,hr,_⟩ := invariant P Q i
  rw [Division.wire,First.Labels.pair_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (code_length B _ (hl.trans (Nat.le_add_right _ Q.natDegree)))) _) (code_length B _ hr)

end Euclid

theorem Written.gcd (hf : Written Γ b f) (hg : Written Γ b g) (v : Visible Γ b) :
    Written Γ b (fun a => EuclideanDomain.gcd (f a) (g a)) := by
  let w := fun a i => Division.wire (b a) (Euclid.state (f a) (g a) i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have init : Word Γ (fun a => w a 0) := First.Labels.writePair hf.word hg.word
  have step : Word Δ (fun z => w z.1 (z.2 + 1)) :=
    Euclid.step (v.weaken inc) (fun z => Euclid.state (f z.1) (g z.1) z.2) (Word.input Δ none)
  have cap := capacity_num v.prime ((hf.degree.add hg.degree).add (Num.const _ 1)) v.size
  have cost := (((Num.const Γ 2).mul cap).add (Num.const Γ 1)).add cap
  have hw := Word.iterate (v := w) init (hf.degree.add (Num.const _ 1)) step cost
    (fun _ _ _ => Euclid.size ..)
  exact (Division.read (b := b)
    (fun a => Euclid.state (f a) (g a) ((f a).natDegree + 1)) hw).2.congr
      (fun _ => Euclid.result ..)

end GI.RAM.Quartic.Factor
