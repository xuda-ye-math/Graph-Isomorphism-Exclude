module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Coordinate

@[expose] public section

/-!
# Producing a witness in the original coefficient basis

The ordered alignment is computed on row operators. Evaluation and
the identity coordinate decode a successful result without solving
another system of unit equations.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM MulOpposite
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches GI.Auxiliary.Projection

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K G C V : α → Type} [∀ i, Field (K i)] [∀ i, Group (G i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {B : ∀ i, Coefficients (K i) (G i) (C i)}

namespace Display

variable {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (h : Display Γ P b c)
variable {r : α → ℕ} (T : ∀ i, Probe (P i))
    {d : ∀ i, Basis (Fin (r i)) (ZMod (p i)) (algebraOver (ZMod (p i)) (T i).E)}
    (w : Correction Γ b d)
    (x y : ∀ i, V i) (g : ∀ i, G i)
    (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) ((P i).ρ.act (g i)⁻¹ (y i))))

include h w hx hy

theorem aligned :
    Word Γ (fun i => unitCode
      (Rectangle.rangeBasis (actionOver (ZMod (p i)) (P i).post) (c i) (b i)).2
      ((T i).align (Double.Base.prime (p i)) (b i)
        (Rectangle.rangeBasis (actionOver (ZMod (p i)) (P i).post) (c i) (b i)).2
        (d i) (x i) (y i) (g i))) :=
  h.right.first (A := fun i => Side.fixed (actionOver (ZMod (p i)) (P i).post).range)
    w x (fun i => (P i).ρ.act (g i)⁻¹ (y i)) hx hy (fun _ => 1) h.read.source.endRing.one

theorem witness (one : ∀ i, (P i).read (x i) = 1) :
    Word Γ (fun i => unitCode (c i)
      ((T i).witness (Double.Base.prime (p i)) (b i)
        (Rectangle.rangeBasis (actionOver (ZMod (p i)) (P i).post) (c i) (b i)).2
        (d i) (x i) (one i) (y i) (g i))) := by
  apply by_unit (h.aligned T w x y g hx hy)
  · intro β e he
    exact (Word.bit _ false).congr fun i => by rw [Probe.witness,he]; rfl
  intro β e u he hu
  have a := (h.right.reindex e).eval (fun i => (u i).val) hu (fun i => x (e i)) (hx.reindex e)
  have out := (h.read.weaken (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩).apply _ a
  refine ((Word.bit _ true).append out).congr fun i => ?_
  rw [Probe.witness,he,Option.map_some]
  change _ = [true] ++ vector (c (e i)) (((P (e i)).overUnits _ (one (e i))).symm (u i)).val
  rw [Anchor.recover_over]
  rfl

end Display
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
