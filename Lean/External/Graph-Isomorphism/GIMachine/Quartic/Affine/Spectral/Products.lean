module

public import GIMachine.Quartic.Affine.Spectral.Arithmetic
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Products

@[expose] public section

/-!
# Iterated powers and Kronecker products

The state of the power loop is one matrix word. Its length is bounded
by the number of tests times the cost of one prime digit, independently
of the exponent.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra Elimination

open GI.Vector.Coordinates.Decompose.Effective
open scoped Kronecker

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Algebra (ZMod (p i)) (F i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (F i)}
    {R : α → Type} {rs : ∀ i, List (R i)} {A B : ∀ i, Matrix (R i) (R i) (F i)}

variable (v : Nonunit.Visible Γ b) (n : Num Γ (fun i => (rs i).length))
    (ord : ∀ i, Listing (rs i))

namespace Table

include v n

theorem tensor {T : α → Type} {ts : ∀ i, List (T i)} {D : ∀ i, Matrix (T i) (T i) (F i)}
    (m : Num Γ (fun i => (ts i).length)) (ha : Table Γ b rs A) (hd : Table Γ b ts D) :
    Table Γ b (fun i => rs i ×ˢ ts i) (fun i => A i ⊗ₖ D i) := by
  apply make v (productLength n m)
  intro β Δ e inc r s hr hs
  obtain ⟨hr₁,hr₂⟩ := hr.parts (m.weaken inc)
  obtain ⟨hs₁,hs₂⟩ := hs.parts (m.weaken inc)
  have w := v.weaken inc
  have x := entry (A := fun z => A (e z)) (ha.weaken inc) w (n.weaken inc) hr₁ hs₁
  have y := entry (A := fun z => D (e z)) (hd.weaken inc) w (m.weaken inc) hr₂ hs₂
  exact w.mul (fun z => A (e z) (r z).1 (s z).1) (fun z => D (e z) (r z).2 (s z).2) x y

include ord

theorem power [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (ha : Table Γ b rs A) {l : α → ℕ} (hl : Num Γ l) :
    Table Γ b rs (fun i => A i ^ l i) := by
  let state := fun i j => encode (b i) (rs i) (A i ^ (j : ℕ))
  let Δ := (Γ.bindFin l).adjoin (fun z => state z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have start : Word Γ (fun i => state i 0) :=
    Word.congr (constOne v n ord) fun i => congrArg (encode (b i) (rs i)) (pow_zero (A i)).symm
  have step : Word Δ (fun z => state z.1 (z.2.val+1)) := by
    apply Word.congr (mul (Γ := Δ) (A := fun z => A z.1 ^ z.2.val) (B := fun z => A z.1)
      (v.weaken inc) (n.weaken inc) (fun z => ord z.1) (Word.input Δ none) (ha.weaken inc))
    intro z
    exact congrArg (encode (b z.1) (rs z.1)) (pow_succ _ _).symm
  have w := probeLength v n
  exact Word.iterateFin (v := state) start hl step ((w.add (Num.const _ 1)).add (w.mul v.prime))
    (fun i j _ => Coeff.vector_length (p := p i) (probes (b i) (rs i))
      (fun x => x.2 ((A i ^ j) x.1.1 x.1.2)))

theorem powers [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (ha : Table Γ b rs A) {l : α → ℕ} (hl : Num Γ l) :
    Table Γ b rs (fun i => Spectrum.powers (rs i) (A i) (l i)) :=
  Word.congr (power v n ord ha hl) fun i => congrArg (encode (b i) (rs i))
    (Spectrum.powers_eq _ (ord i) _ _).symm

end Table
end GI.RAM.Quartic.Spectral

