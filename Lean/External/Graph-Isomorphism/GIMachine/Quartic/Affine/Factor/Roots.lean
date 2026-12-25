module

public import GIMachine.Quartic.Affine.Factor.Search
public import GIMachine.Quartic.Affine.Norm.Interface

@[expose] public section

/-!
# Ordered finite-field root candidates on the polynomial RAM

At a positive degree the loop expands one entire level at a time.
Every level contains at most the original degree many polynomials,
each of degree at most the original degree. The last pass normalizes
the constant terms in the exact order produced by factorization.
-/

noncomputable section

namespace GI.RAM.Quartic.Factor

open Module Polynomial GI.FiniteAlgebra Formula Elimination Nonunit First.Image

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    {f g : ∀ a, (L a)[X]} {x : ∀ a, L a} {n : α → ℕ}

variable [∀ a, DecidableEq (L a)]

namespace Written

theorem levels (hf : Written Γ b f) (v : Visible Γ b)
    (hd : ∀ a, 0 < (f a).natDegree) :
    Roster Γ b (fun a => level (p a) (b a) (f a) (f a).natDegree) := by
  let state := fun a j => pack (b a) (level (p a) (b a) (f a) j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => state z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  let xs := fun z : α × ℕ => level (p z.1) (b z.1) (f z.1) z.2
  have old : Roster Δ (fun z => b z.1) xs := Word.input Δ none
  have first : Word Γ (fun a => state a 0) := (Roster.single hf).word
  have step : Word Δ (fun z => state z.1 (z.2+1)) :=
    (old.collect (fun z => branch (p z.1) (b z.1))
      (old.entries.split ((v.weaken inc).liftFin (fun z => (xs z).length)))).word
  apply Word.iterate (v := state) first hf.degree step (storage_num v hf.degree)
  intro a j _
  obtain ⟨hl,he⟩ := level_size (p a) (b a) (f a) (hd a) j
  exact pack_size (b a) _ hl he

theorem positive_candidates (hf : Written Γ b f) (v : Visible Γ b)
    (hd : ∀ a, 0 < (f a).natDegree) :
    Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      (rootCandidates (p a) (b a) (f a))) := by
  let xs := fun a => level (p a) (b a) (f a) (f a).natDegree
  let k := fun a => (xs a).length
  have hs := hf.levels v hd
  have w := v.liftFin k
  have hc := hs.entries.coeff w (Num.const _ 0)
  have hi := w.inverse _ (hs.entries.leading w)
  have hx := w.neg _ (w.mul _ _ hc hi)
  apply (map_rows (I := fun a => (L a)[X]) (l := xs)
    (cs := fun a => (Coordinates.fromBasis (b a)).tests)
    (fun _ g => -(g.coeff 0 * g.leadingCoeff⁻¹)) hs.count hx).congr
  intro a
  rw [level_candidates _ _ _ (hd a)]

theorem candidates (hf : Written Γ b f) (v : Visible Γ b) :
    Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      (rootCandidates (p a) (b a) (f a))) := by
  refine cases_word (bit_isZero hf.degree) ?_ ?_
  · apply (empty (fun z => (Coordinates.fromBasis (b z.val)).tests)).congr
    intro z
    rw [rootCandidates,GI.FiniteAlgebra.factor,ite_eq_left z.property]
    rfl
  exact (hf.reindex Subtype.val).positive_candidates (v.reindex Subtype.val)
    (fun z => Nat.pos_of_ne_zero z.property)

end Written

theorem binomial (v : Visible Γ b) (hn : Num Γ n)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a))) :
    Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      (rootCandidates (p a) (b a) (X ^ n a - C (x a)))) :=
  ((Written.variable_pow v hn).sub (Written.constant v hx) v).candidates v

end GI.RAM.Quartic.Factor

namespace GI.RAM.Quartic.Nonunit

theorem binomialRoots : BinomialRoots := by
  intro α Γ p e _ L _ _ _ _ b v r x hr _ hx
  exact Factor.binomial (x := fun a => (x a : L a)) v hr hx

end GI.RAM.Quartic.Nonunit
