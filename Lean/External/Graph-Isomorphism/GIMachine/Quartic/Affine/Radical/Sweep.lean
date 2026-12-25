module

public import GIMachine.Quartic.Affine.Radical.Stack
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# Polynomial iteration of the coefficient sweeps

At degree k the left multiplier uses one stored coefficient matrix.
All output coefficients use the same multiplier. The matrix stack
has a fixed number of frames even when the eliminated polynomial
matrix would have a much larger degree.
-/

noncomputable section

namespace GI.RAM.Quartic.Affine.Radical

open Formula Polynomial

variable {α : Type} {Γ : Context α} {p n m k d : α → ℕ}
    {A B : ∀ a, Square (n a) (ZMod (p a))}
    {P : ∀ a, Square (n a) (ZMod (p a))[X]}

theorem zero_matrix (p : α → ℕ) (hn : Num Γ n) :
    Word Γ (fun a => Coeff.finMatrix (0 : Square (n a) (ZMod (p a)))) := by
  apply matrix_word hn hn
  intro β Δ e r hr i j hi hj
  exact Coeff.zero _ _

theorem one_matrix (hp : Num Γ p) (hn : Num Γ n) :
    Word Γ (fun a => Coeff.finMatrix (1 : Square (n a) (ZMod (p a)))) := by
  apply matrix_word hn hn
  intro β Δ e r hr i j hi hj
  apply (Coeff.iteEq hi hj (Coeff.one (hp.pull e r hr)) (Coeff.zero _ _)).congr
  intro a
  simp only [Matrix.one_apply, Fin.val_inj]

theorem strict_lower (hn : Num Γ n) (h : Word Γ (fun a => Coeff.finMatrix (A a))) :
    Word Γ (fun a => Coeff.finMatrix (lower (A a))) := by
  apply matrix_word hn hn
  intro β Δ e r hr i j hi hj
  have hv := entry (hn.pull e r hr) (h.pull e r hr) i j hi hj
  exact Coeff.iteLt hj hi hv (Coeff.zero _ _)

theorem startStack (hp : Num Γ p) (hn : Num Γ n) (hm : Num Γ m)
    (h : Word Γ (fun a => Coeff.finMatrix (A a))) :
    Word Γ (fun a => stack (m a) (pencil (A a))) := by
  apply stack_word hm
  have hi := Num.finIndex Γ m
  apply (Word.iteEq hi (Num.const _ 0) ((one_matrix hp hn).liftFin m)
    (Word.iteEq hi (Num.const _ 1) (h.liftFin m) ((zero_matrix p hn).liftFin m))).congr
  intro z
  simp only [part_pencil]
  split
  · rfl
  split <;> rfl

variable [∀ a, Fact (p a).Prime]

theorem subtract (hp : Num Γ p) (hn : Num Γ n)
    (hA : Word Γ (fun a => Coeff.finMatrix (A a)))
    (hB : Word Γ (fun a => Coeff.finMatrix (B a))) :
    Word Γ (fun a => Coeff.finMatrix (A a - B a)) := by
  apply matrix_word hn hn
  intro β Δ e r hr i j hi hj
  have hd := hn.pull (Δ := Δ) e r hr
  exact (entry hd (hA.pull e r hr) i j hi hj).sub
    (entry hd (hB.pull e r hr) i j hi hj) (hp.pull e r hr)

theorem single_part (hp : Num Γ p) (hn : Num Γ n)
    (h : Word Γ (fun a => stack (m a) (P a)))
    (hk : Num Γ k) (hk' : ∀ a, k a < m a)
    (hd : Num Γ d) (hd' : ∀ a, d a < m a) :
    Word Γ (fun a => Coeff.finMatrix (part (sweep (P a) (k a)) (d a))) := by
  have old := stack_at h hd hd'
  have mult := strict_lower hn (stack_at h hk hk')
  have low := stack_at h (hd.sub hk) (fun a => lt_of_le_of_lt (Nat.sub_le _ _) (hd' a))
  have updated := subtract hp hn old (Coeff.matrix_mul hp hn mult low)
  apply (Word.iteLe hk hd updated old).congr
  intro a
  simp only [part_sweep]
  split <;> rfl

theorem sweep_word (hp : Num Γ p) (hn : Num Γ n) (hm : Num Γ m)
    (h : Word Γ (fun a => stack (m a) (P a))) (hk : Num Γ k) (hk' : ∀ a, k a < m a) :
    Word Γ (fun a => stack (m a) (sweep (P a) (k a))) := by
  apply stack_word hm
  exact single_part (hp.liftFin m) (hn.liftFin m) (h.liftFin m) (hk.liftFin m)
    (fun z => hk' z.1) (Num.finIndex Γ m) (fun z => z.2.isLt)

theorem triangle_word (hp : Num Γ p) (hn : Num Γ n) (hk : Num Γ k)
    (h : Word Γ (fun a => Coeff.finMatrix (A a))) :
    Word Γ (fun a => stack (k a+1) (triangle (A a) (k a))) := by
  let v := fun a i => stack (k a+1) (triangle (A a) i)
  let Δ := (Γ.bindFin k).adjoin (fun z => v z.1 z.2.val)
  have hm := hk.add (Num.const Γ 1)
  have hd : Num Δ (fun z => n z.1) := hn.pull Sigma.fst (fun t => some (some t)) (fun _ _ => rfl)
  have hl : Num Δ (fun z => p z.1) := hp.pull Sigma.fst (fun t => some (some t)) (fun _ _ => rfl)
  have hw : Num Δ (fun z => k z.1+1) := hm.pull Sigma.fst (fun t => some (some t)) (fun _ _ => rfl)
  have hi : Num Δ (fun z => z.2.val) := (Num.finIndex Γ k).pull id some (fun _ _ => rfl)
  have old : Word Δ (fun z => stack (k z.1+1) (triangle (A z.1) z.2.val)) := Word.input Δ none
  have next := sweep_word hl hd hw old (hi.add (Num.const Δ 1)) (fun z => Nat.succ_lt_succ z.2.isLt)
  exact Word.iterateFin (v := v) (startStack hp hn hm h) hk next (room_num hp hn hm)
    (fun _ _ _ => stack_bound _ _)

end GI.RAM.Quartic.Affine.Radical
