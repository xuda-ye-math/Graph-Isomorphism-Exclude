module

public import GIMachine.Quartic.Elimination.Suffix
public import GIMachine.Quartic.Affine.Nonunit.Basis

@[expose] public section

/-!
# A displayed module over a finite extension

The field operations use the scalar basis. A vector has only its
prime-field measurements. Expansion uses a rectangular array of
scalar products in vector-major order.
-/

noncomputable section

namespace GI.RAM.Quartic

open Module GI.FiniteAlgebra Formula Elimination

variable {α : Type} {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, Module (K i) (V i)]

structure ScalarSpace (Γ : Context α)
    (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (a : ∀ i, Coordinates (ZMod (p i)) (V i)) : Prop where
  field : Nonunit.Visible Γ b
  width : Num Γ (fun i => (a i).tests.length)
  act : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (c : ∀ z, K (e z)) (v : ∀ z, V (e z)),
      Word Δ (fun z => row (Coordinates.fromBasis (b (e z))).tests (c z)) →
      Word Δ (fun z => row (a (e z)).tests (v z)) →
      Word Δ (fun z => row (a (e z)).tests (c z • v z))

namespace ScalarSpace

variable {Γ : Context α} {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {a : ∀ i, Coordinates (ZMod (p i)) (V i)} (h : ScalarSpace Γ b a)

include h

theorem weaken {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    ScalarSpace Δ (fun z => b (e z)) (fun z => a (e z)) := by
  refine ⟨h.field.weaken inc,h.width.weaken inc,?_⟩
  intro γ Θ f nxt
  exact h.act (e := e ∘ f) ⟨nxt.port ∘ inc.port,fun i z =>
    (nxt.value (inc.port i) z).trans (inc.value i (f z))⟩

theorem liftFin (n : α → ℕ) :
    ScalarSpace (Γ.bindFin n) (fun z => b z.1) (fun z => a z.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

set_option maxHeartbeats 470000 in
theorem line {v : ∀ i, V i} (hv : Word Γ (fun i => row (a i).tests (v i))) :
    Word Γ (fun i => rows (a i).tests
      ((Coordinates.fromBasis (b i)).gens.map fun c => c • v i)) := by
  let l := fun i => (Coordinates.fromBasis (b i)).gens
  let n := fun i => (l i).length
  apply map_rows (p := p) (V := V) (cs := fun i => (a i).tests) (l := l) (fun i c => c • v i) h.field.height
  exact h.act (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩ (fun z => (l z.1).get z.2)
    (fun z => v z.1) (all_rows (V := K) (p := p) (xs := l) (cs := fun i => (Coordinates.fromBasis (b i)).tests) h.field.width h.field.basis) (hv.liftFin n)

set_option maxHeartbeats 800000 in
theorem expand {xs : ∀ i, List (V i)} (hx : Word Γ (fun i => rows (a i).tests (xs i))) :
    Word Γ (fun i => rows (a i).tests (ExtensionRows.expand (b i) (xs i))) := by
  let n := fun i => (xs i).length
  exact Inspect.collect (fun i => (a i).tests) xs
    (fun i x => (Coordinates.fromBasis (b i)).gens.map fun c => c • x)
    (count hx) ((h.liftFin n).line (all_rows h.width hx))

variable [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]

theorem member {xs : ∀ i, List (V i)} {v : ∀ i, V i}
    (hx : Word Γ (fun i => rows (a i).tests (xs i)))
    (hv : Word Γ (fun i => row (a i).tests (v i))) :
    Num Γ (fun i => First.Image.bit (v i ∈ rowSpan (K i) (xs i))) := by
  apply (Elimination.member a (fun i => ExtensionRows.expand (b i) (xs i)) v
    h.field.prime (h.expand hx) hv).congr
  intro i
  rw [ExtensionRows.expand_span]
  rfl

theorem select {xs : ∀ i, List (V i)} (hx : Word Γ (fun i => rows (a i).tests (xs i))) :
    Word Γ (fun i => rows (a i).tests (ExtensionRows.select (K i) (xs i))) := by
  apply select_rows h.width hx
  intro β Δ e inc j hj
  have s := h.weaken inc
  exact s.member (drop_rows s.width (hx.weaken inc) (hj.add (Num.const _ 1)))
    (row_at s.width (hx.weaken inc) hj)

theorem basis (hv : Word Γ (fun i => rows (a i).tests (a i).gens)) :
    Word Γ (fun i => rows (a i).tests
      (Coordinates.fromBasis (ExtensionRows.basis (K i) (a i))).gens) :=
  (h.select hv).congr fun i => by rw [ExtensionRows.basis_gens]

end ScalarSpace
end GI.RAM.Quartic
