module

public import GIMachine.Quartic.Affine.Spectral.Table
public import GIMachine.Quartic.Affine.Scalars.Coordinates

@[expose] public section

/-!
# Reading native probes as consecutive blocks of prime-field digits

The probes of a restricted space occur in the same order as the
original probes. Within a block the scalar test varies fastest.
A program can therefore read a single field element or write the whole
row without accessing elements of the underlying module directly.
-/

noncomputable section

namespace GI.RAM.Quartic.Columns

open Formula Module GI.FiniteAlgebra Elimination Spectral

section

variable {p k : ℕ} [Fact p.Prime] {K W : Type} [Field K] [Algebra (ZMod p) K]
    [AddCommGroup W] [Module K W] [Module (ZMod p) W] [IsScalarTower (ZMod p) K W]
    (b : Basis (Fin k) (ZMod p) K) (a : Coordinates K W)

abbrev restrict := Transport.expanded (Coordinates.fromBasis b) a

abbrev indices := a.tests ×ˢ (Coordinates.fromBasis b).tests

theorem encode (w : W) :
    row (restrict b a).tests w =
      Coeff.vector (indices b a) (fun z => z.2 (z.1 w)) := by
  change Codec.nat.list.put _ = Codec.nat.list.put
    ((a.tests.flatMap fun c => (Coordinates.fromBasis b).tests.map fun t => (c,t)).map
      fun z => (z.2 (z.1 w)).val)
  simp only [values,restrict,Transport.expanded,List.map_flatMap,List.map_map]
  rfl

end

variable {α : Type} {Γ : Context α}
    {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (K i) (W i)]
    [∀ i, Module (ZMod (p i)) (W i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (W i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {a : ∀ i, Coordinates (K i) (W i)}

theorem read (v : Nonunit.Visible Γ b) {w : ∀ i, W i}
    (h : Word Γ (fun i => row (restrict (b i) (a i)).tests (w i)))
    {r : ∀ i, W i →ₗ[K i] K i} (hr : At Γ (fun i => (a i).tests) r) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (r i (w i))) := by
  let cs := fun i => (Coordinates.fromBasis (b i)).tests
  let m := fun i => (cs i).length
  let j := fun z : Σ i, Fin (m i) => (cs z.1).get z.2
  have hj : At (Γ.bindFin m) (fun z => cs z.1) j :=
    ⟨Sigma.snd,Num.finIndex Γ m,fun _ => rfl⟩
  obtain ⟨l,hl,el⟩ := (hr.liftFin m).pair hj (v.width.liftFin m)
  have t := h.congr fun i => encode (b i) (a i) (w i)
  apply write_row v.width
  apply (Coeff.get (Γ := Γ.bindFin m) (p := fun z => p z.1)
    (cs := fun z => indices (b z.1) (a z.1))
    (v := fun z u => u.2 (u.1 (w z.1))) (t.liftFin m) (j := l) hl).congr
  intro z
  rw [el z]

theorem write (v : Nonunit.Visible Γ b) (n : Num Γ (fun i => (a i).tests.length))
    (w : ∀ i, W i)
    (h : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ r : ∀ z, W (e z) →ₗ[K (e z)] K (e z), At Δ (fun z => (a (e z)).tests) r →
        Word Δ (fun z => row (Coordinates.fromBasis (b (e z))).tests (r z (w (e z))))) :
    Word Γ (fun i => row (restrict (b i) (a i)).tests (w i)) := by
  let l := fun i => indices (b i) (a i)
  let m := fun i => (l i).length
  let z := fun u : Σ i, Fin (m i) => (l u.1).get u.2
  have hs : At (Γ.bindFin m) (fun u => l u.1) z :=
    ⟨Sigma.snd,Num.finIndex Γ m,fun _ => rfl⟩
  obtain ⟨t,⟨j,hj,ej⟩⟩ := hs.parts (v.width.liftFin m)
  have hw := h (Δ := Γ.bindFin m) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun u => (z u).1) t
  apply Word.congr _ (fun i => (encode (b i) (a i) (w i)).symm)
  apply Coeff.write_vector (p := p) (cs := l)
    (v := fun i x => x.2 (x.1 (w i))) (productLength n v.width)
  apply (value_at (Γ := Γ.bindFin m) (p := fun u => p u.1)
    (V := fun u => K u.1) (cs := fun u => (Coordinates.fromBasis (b u.1)).tests)
    (x := fun u => (z u).1 (w u.1)) hw (j := j) hj).congr
  intro u
  rw [ej u]

end GI.RAM.Quartic.Columns
