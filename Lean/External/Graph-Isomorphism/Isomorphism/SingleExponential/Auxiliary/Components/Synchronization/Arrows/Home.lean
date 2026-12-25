module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Stabilizer

@[expose] public section

/-!
# The commutant action of an arbitrary displayed stabilizer element
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.Derived
open GI.Position.Batches Module Formula First First.Image GI.Faithful
open GI.RAM.Quartic GI.FiniteAlgebra First.Quartic.Inflation BasisRAM Ideals Aggregate
open GI.FiniteAlgebra.Transport

theorem Arrows.restrictedMap {α : Type} {Γ : Context α} {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {V C : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module (ZMod (p i)) (C i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {T : ∀ i, C i →ₗ[ZMod (p i)] C i} {f : ∀ i, V i →ₗ[ZMod (p i)] C i}
    (op : BasisRAM.Map Γ b c f) (hi : ∀ i, Function.Injective (f i))
    (t : BasisRAM.Map Γ c c T) (S : ∀ i, V i →ₗ[ZMod (p i)] V i)
    (eq : ∀ i v, T i (f i v) = f i (S i v)) : BasisRAM.Map Γ b b S := by
  have cols := (op.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n)
  have mapped := (t.liftFin n).apply (fun z => f z.1 (b z.1 z.2)) cols
  have y := (op.liftFin n).back (fun z => hi z.1)
    (fun z => S z.1 (b z.1 z.2))
    (mapped.congr fun z => congrArg (vector (c z.1)) (eq z.1 (b z.1 z.2)))
  exact ⟨op.source, op.source, op.source.collect b (fun i => S i) y⟩

namespace Listed

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    (h : Listed Γ q d A)
include h

theorem homeAction (g : ∀ i, home (A i))
    (hg : Scan.Table Γ (fun i => (q i).u (g i).val)) :
    BasisRAM.Map Γ
      (fun i => (opBasis ((q i).localBasis d ((A i).c (A i).first)).2
        ((A i).rules.K (A i).first)).2)
      (fun i => (opBasis ((q i).localBasis d ((A i).c (A i).first)).2
        ((A i).rules.K (A i).first)).2)
      (fun i => (stabilizerAction (A i).rules (A i).first (g i)).toLinearMap) := by
  have op := h.homeOperators
  have z : Num Γ (fun i => (A i).first.val) := Num.const Γ 0
  have t := h.transport (fun i => (A i).first) (fun i => (A i).first) z z
    (fun i => (g i).val) hg (fun i => ((A i).action.mem_stabilizer _ _).mp (g i).property)
  exact Arrows.restrictedMap op (fun _ => Subtype.val_injective) t
    (fun i => (stabilizerAction (A i).rules (A i).first (g i)).toLinearMap)
    (fun i x => (stabilizerAction_apply (A i).rules (A i).first (g i) x).symm)

end Listed

end GI.RAM.Auxiliary.SingleExponential.Components
