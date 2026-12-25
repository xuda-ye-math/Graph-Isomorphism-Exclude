module

public import GIMachine.Quartic.Affine.Spectral.Index
public import GIMachine.Quartic.Affine.Nonunit.Visible

@[expose] public section

/-!
# Matrix words in the scalar basis

The list of tests is ordered by row, then column, then scalar digit.
A table can be built from entry computations and conversely supports
random access using the same order.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra Elimination

section

variable {F R : Type} {p k : ℕ} [Fact p.Prime] [Field F] [Algebra (ZMod p) F]
    (b : Basis (Fin k) (ZMod p) F) (rs : List R)

abbrev probes := (rs ×ˢ rs) ×ˢ (Coordinates.fromBasis b).tests

def encode (A : Matrix R R F) :=
  Coeff.vector (probes b rs) fun z => z.2 (A z.1.1 z.1.2)

end

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Algebra (ZMod (p i)) (F i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (F i)}
    {R : α → Type} {rs : ∀ i, List (R i)} {A B : ∀ i, Matrix (R i) (R i) (F i)}

abbrev Table (Γ : Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (F i))
    (rs : ∀ i, List (R i)) (A : ∀ i, Matrix (R i) (R i) (F i)) :=
  Word Γ (fun i => encode (b i) (rs i) (A i))

theorem productLength {X Y : α → Type} {xs : ∀ a, List (X a)} {ys : ∀ a, List (Y a)}
    (m : Num Γ (fun a => (xs a).length)) (n : Num Γ (fun a => (ys a).length)) :
    Num Γ (fun a => (xs a ×ˢ ys a).length) :=
  (m.mul n).congr fun _ => (List.length_product ..).symm

theorem probeLength (v : Nonunit.Visible Γ b) (n : Num Γ (fun i => (rs i).length)) :
    Num Γ (fun i => (probes (b i) (rs i)).length) :=
  productLength (productLength n n) v.width

namespace Table

theorem entry (h : Table Γ b rs A) (v : Nonunit.Visible Γ b)
    (n : Num Γ (fun i => (rs i).length)) {r s : ∀ i, R i}
    (hr : At Γ rs r) (hs : At Γ rs s) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (A i (r i) (s i))) := by
  let cs := fun i => (Coordinates.fromBasis (b i)).tests
  let m := fun i => (cs i).length
  let j := fun z : Σ i, Fin (m i) => (cs z.1).get z.2
  have hj : At (Γ.bindFin m) (fun z => cs z.1) j :=
    ⟨Sigma.snd,Num.finIndex Γ m,fun _ => rfl⟩
  obtain ⟨l,hl,el⟩ := ((hr.pair hs n).liftFin m).pair hj (v.width.liftFin m)
  apply write_row v.width
  apply (Coeff.get (Γ := Γ.bindFin m) (p := fun z => p z.1)
    (cs := fun z => probes (b z.1) (rs z.1))
    (v := fun z w => w.2 (A z.1 w.1.1 w.1.2)) (h.liftFin m) (j := l) hl).congr
  intro z
  rw [el z]

theorem make (v : Nonunit.Visible Γ b) (n : Num Γ (fun i => (rs i).length))
    (h : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ r s : ∀ z, R (e z), At Δ (fun z => rs (e z)) r → At Δ (fun z => rs (e z)) s →
        Word Δ (fun z => row (Coordinates.fromBasis (b (e z))).tests
          (A (e z) (r z) (s z)))) : Table Γ b rs A := by
  let l := fun i => probes (b i) (rs i)
  let m := fun i => (l i).length
  let z := fun w : Σ i, Fin (m i) => (l w.1).get w.2
  have hs : At (Γ.bindFin m) (fun w => l w.1) z :=
    ⟨Sigma.snd,Num.finIndex Γ m,fun _ => rfl⟩
  obtain ⟨t,⟨j,hj,ej⟩⟩ := hs.parts (v.width.liftFin m)
  obtain ⟨hr,hc⟩ := t.parts (n.liftFin m)
  have a := h (Δ := Γ.bindFin m) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun w => (z w).1.1) (fun w => (z w).1.2) hr hc
  apply Coeff.write_vector (p := p) (cs := l)
    (v := fun i w => w.2 (A i w.1.1 w.1.2)) (probeLength v n)
  apply (value_at (Γ := Γ.bindFin m) (p := fun w => p w.1)
    (V := fun w => F w.1) (cs := fun w => (Coordinates.fromBasis (b w.1)).tests)
    (x := fun w => A w.1 (z w).1.1 (z w).1.2) a (j := j) hj).congr
  intro w
  rw [ej w]

end Table
end GI.RAM.Quartic.Spectral

