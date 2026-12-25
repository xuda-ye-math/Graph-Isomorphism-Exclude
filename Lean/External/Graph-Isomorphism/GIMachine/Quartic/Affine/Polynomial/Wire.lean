module

public import GIMachine.Quartic.Affine.Polynomial.Scan
public import GIMachine.Quartic.Affine.Factor.Base
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# The live pair of polynomial words

A single framed register holds the quotient prefix and the remaining
dividend. Each part uses at most the larger of the two input lengths
in field coordinates, plus one row.
-/

namespace GI.RAM.Quartic.Factor.Division

noncomputable section

open Module Polynomial GI.FiniteAlgebra Formula Elimination Nonunit

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    {f g : ∀ a, (L a)[X]}

section Encoding

variable {q k : ℕ} [Fact q.Prime] {K : Type} [Field K] [Algebra (ZMod q) K]

def wire (B : Basis (Fin k) (ZMod q) K) (s : K[X] × K[X]) :=
  First.Labels.pair (code B s.1) (code B s.2)

def room (q k d : ℕ) : ℕ :=
  2 * capacity q (d+1) k + 1 + capacity q (d+1) k

theorem bound (B : Basis (Fin k) (ZMod q) K) (P Q : K[X]) (i : ℕ) :
    (wire B (state P Q i)).length ≤ room q k (Q.natDegree + passes P Q) := by
  rw [wire,First.Labels.pair_length]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (code_length B _ (size P Q i).1)) _)
    (code_length B _ (size P Q i).2)

end Encoding

theorem count (hf : Written Γ b f) (hg : Written Γ b g) :
    Num Γ (fun a => passes (f a) (g a)) :=
  (hf.degree.add (Num.const Γ 1)).sub hg.degree

theorem budget (hf : Written Γ b f) (hg : Written Γ b g) (v : Visible Γ b) :
    Num Γ (fun a => room (p a) (e a) ((g a).natDegree + passes (f a) (g a))) := by
  have h := capacity_num v.prime ((hg.degree.add (count hf hg)).add (Num.const Γ 1)) v.size
  exact (((Num.const Γ 2).mul h).add (Num.const Γ 1)).add h

theorem read (s : ∀ a, (L a)[X] × (L a)[X]) (h : Word Γ (fun a => wire (b a) (s a))) :
    Written Γ b (fun a => (s a).1) ∧ Written Γ b (fun a => (s a).2) :=
  First.Labels.readPair h

end

end GI.RAM.Quartic.Factor.Division
