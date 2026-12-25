module

public import GIMachine.Quartic.Affine.Polynomial.Wire
public import GIMachine.Quartic.Affine.Factor.Operations

@[expose] public section

/-!
# Polynomial division on the register machine

Each pass reads one dividend coefficient and the leading coefficient
of the divisor. The scan count depends only on the two input degrees.
-/

namespace GI.RAM.Quartic.Factor.Division

noncomputable section

open Module Polynomial GI.FiniteAlgebra Formula Elimination Nonunit

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    {f g : ∀ a, (L a)[X]}
    {j : α → ℕ}

theorem term_word (hf : Written Γ b f) (hg : Written Γ b g) (v : Visible Γ b)
    (hj : Num Γ j) : Written Γ b (fun a => term (f a) (g a) (j a)) :=
  Written.monomial v hj (v.mul _ _ (hf.coeff v (hg.degree.add hj))
    (v.inverse _ (hg.leading v)))

theorem step_word (hg : Written Γ b g) (v : Visible Γ b)
    (hj : Num Γ j) (s : ∀ a, (L a)[X] × (L a)[X])
    (h : Word Γ (fun a => wire (b a) (s a))) :
    Word Γ (fun a => wire (b a) (update (g a) (j a) (s a))) := by
  obtain ⟨hq,hr⟩ := read s h
  have hz := term_word hr hg v hj
  exact First.Labels.writePair (hq.add hz v).word (hr.sub (hg.mul hz v) v).word

theorem iterate (hf : Written Γ b f) (hg : Written Γ b g) (v : Visible Γ b) :
    Word Γ (fun a => wire (b a) (state (f a) (g a) (passes (f a) (g a)))) := by
  let n := fun a => passes (f a) (g a)
  let w := fun a i => wire (b a) (state (f a) (g a) i)
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨fun t => some (some t),fun _ _ => rfl⟩
  have length : Num Γ n := count hf hg
  have index : Num Δ (fun z => z.2.val) := (Num.finIndex Γ n).pull id some (fun _ _ => rfl)
  have first : Word Γ (fun a => w a 0) :=
    First.Labels.writePair (Written.zero v).word hf.word
  have next : Word Δ (fun z => w z.1 (z.2.val+1)) :=
    step_word (hg.weaken inc) (v.weaken inc)
      ((length.weaken inc).sub (index.add (Num.const Δ 1)))
      (fun z => state (f z.1) (g z.1) z.2.val) (Word.input Δ none)
  exact Word.iterateFin (v := w) first length next (budget hf hg v) (fun _ _ _ => bound ..)

end

end GI.RAM.Quartic.Factor.Division
