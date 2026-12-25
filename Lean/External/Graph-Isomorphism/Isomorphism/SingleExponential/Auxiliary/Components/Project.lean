module

public import GIMachine.Auxiliary.SingleExponential.Components.Projections
public import Isomorphism.SingleExponential.Auxiliary.Components.View

@[expose] public section

/-!
# Displaying the projected bases

Apply each idempotent projection to a basis of its domain. The reduced
rows depend only on the resulting subspace, so the same coordinates
are obtained for every choice of generators of the two ideals.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM
open GI.Position

section

variable {α : Type} {Γ : Context α} {p m n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V W : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (V i)}
    {d : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (W i)}

theorem image (T : ∀ i, V i →ₗ[ZMod (p i)] W i)
    (U : ∀ i, Submodule (ZMod (p i)) (W i)) (e : ∀ i, LinearMap.range (T i) = U i)
    (h : BasisRAM.Map Γ b d T) :
    BasisRAM.Map Γ (fun i => (standardBasis (d i) (U i)).2) d (fun i => (U i).subtype) := by
  let l := fun i => ((List.finRange (m i)).map (b i)).map (T i)
  have s (i) : rowSpan (ZMod (p i)) (l i) = U i := by
    rw [row_span_map,rowSpan_basis,Submodule.map_top,e]
  let c := fun i => explicitBasis (d i) (U i) (l i) (s i)
  have eq : c = fun i => standardBasis (d i) (U i) := funext fun i => explicitBasis_eq _ _ _ _
  have k : BasisRAM.Map Γ (fun i => (c i).2) d (fun i => (U i).subtype) :=
    h.target.embedded U l s h.images
  rwa [eq] at k

end

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]

structure Marked (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (z : ∀ i, (q i).Address) : Prop where
  left : Word Γ (fun i => vector (q i).ambient.2 (z i).1.val.val)
  right : Word Γ (fun i => vector (q i).ambient.2 (z i).2.val.val)

variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable {z : ∀ i, (q i).Address}

namespace Marked

variable (u : Marked Γ q z)
include u

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Marked Δ (fun i => q (e i)) (fun i => z (e i)) :=
  ⟨u.left.weaken f,u.right.weaken f⟩

theorem liftFin (n : α → ℕ) : Marked (Γ.bindFin n) (fun i => q i.1) (fun i => z i.1) :=
  u.weaken ⟨some,fun _ _ => rfl⟩

variable (h : View Γ q)
include h

theorem cut (x : ∀ i, W i) (hx : Word Γ (fun i => vector (q i).ambient.2 (x i))) :
    Word Γ (fun i => vector (q i).ambient.2
      (GI.Auxiliary.SingleExponential.Components.cut (q i).P (q i).R (z i) (x i))) :=
  h.algebra.mul _ _ (h.algebra.mul _ _ u.left hx) u.right

theorem columns :
    BasisRAM.Map Γ (fun i => ((q i).ub (z i)).2) (fun i => (q i).ambient.2)
      (fun i => ((q i).rightSpace (z i)).subtype) := by
  let n := fun i => (q i).ambient.1
  have s := h.space.target
  apply image (b := fun i => (q i).ambient.2) (fun i => (q i).rightMap (z i)) _
    (fun i => (q i).right_range (z i))
  refine ⟨s,s,s.collect _ (fun i => (q i).rightMap (z i)) ?_⟩
  exact (h.algebra.liftFin n).mul _ _
    ((s.liftFin n).entry Sigma.snd (Num.finIndex Γ n)) (u.right.liftFin n)

theorem rows :
    BasisRAM.Map Γ (fun i => ((q i).lb (z i)).2) (fun i => (q i).ambient.2)
      (fun i => ((q i).leftSpace (z i)).subtype) := by
  let n := fun i => (q i).ambient.1
  have s := h.space.target
  apply image (b := fun i => (q i).ambient.2) (fun i => (q i).leftMap (z i)) _
    (fun i => (q i).left_range (z i))
  refine ⟨s,s,s.collect _ (fun i => (q i).leftMap (z i)) ?_⟩
  exact (h.algebra.liftFin n).mul _ _ (u.left.liftFin n)
    ((s.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

theorem rectangle :
    BasisRAM.Map Γ (fun i => ((q i).vb (z i)).2) (fun i => (q i).ambient.2)
      (fun i => ((q i).space (z i)).subtype) := by
  let n := fun i => (q i).dimension
  apply image (b := fun i => (q i).vBasis.2) (fun i => (q i).pieceMap (z i)) _
    (fun i => (q i).piece_range (z i))
  refine ⟨h.space.source,h.space.target,h.space.source.collect _
    (fun i => (q i).pieceMap (z i)) ?_⟩
  exact (u.liftFin n).cut (h.liftFin n) _
    ((h.space.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n))

end Marked
end GI.RAM.Auxiliary.SingleExponential.Components
