module

public import Isomorphism.SingleExponential.Auxiliary.Components.Project
public import GIMachine.First.Affine.Chart.Seed.Stages
public import GIMachine.Quartic.Affine.Principal.Bits
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows

@[expose] public section

/-!
# Movement of displayed rectangle addresses

The evaluator gives actual permitted lifts. Their conjugations on
primitive central idempotents are independent of the choice of lifts,
so comparison of images gives the equality test for the orbit scan.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM
open First.Affine.Chart

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable {z t : ∀ i, (q i).Address}

theorem vector_injective {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] (b : Basis (Fin n) (ZMod p) V) :
    Function.Injective (vector b) :=
  Codec.nat.list.injective.comp (Affine.values_injective (axes b))

theorem Marked.equal (u : Marked Γ q z) (v : Marked Γ q t) :
    Num Γ (fun i => bit (z i = t i)) := by
  apply (bit_and (Affine.Principal.equal_num u.left v.left)
    (Affine.Principal.equal_num u.right v.right)).congr
  intro i
  apply congrArg bit
  rw [(vector_injective (q i).ambient.2).eq_iff,(vector_injective (q i).ambient.2).eq_iff]
  exact propext ⟨fun e => Prod.ext (Subtype.ext (Subtype.ext e.1))
    (Subtype.ext (Subtype.ext e.2)),fun e => by rw [e]; exact ⟨rfl,rfl⟩⟩

variable [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]

namespace Presented

variable (h : Presented Γ q)
include h

theorem slide (P : ∀ i, Family (ZMod (p i)) (G i) (W i))
    (hp : Word Γ (fun i => matrix (q i).ambient.2 ((q i).gens.map fun g =>
      ((P i).lift g).val)))
    (x : ∀ i, (P i).Center) (hx : Word Γ (fun i => vector (q i).ambient.2 (x i).val.val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector (q i).ambient.2 ((P i).labels.act (x i) (g i)).val.val) := by
  let a := fun i => (q i).evaluated (P i) (g i)
  have ha := h.evaluated P hp g hg
  have hi := inverse h.algebra a ha
  apply (h.algebra.mul _ _ (h.algebra.mul _ _ hi hx) ha).congr
  intro i
  exact congrArg (vector (q i).ambient.2)
    ((P i).moved ((q i).allowed _ _) (x i)).symm

theorem move (u : Marked Γ q z) (g : ∀ i, G i)
    (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Marked Γ q (fun i => (motion (q i).P (q i).R).act (z i) (g i)) :=
  ⟨h.slide _ h.rLifts (fun i => (z i).1) u.left g hg,
    h.slide _ h.pLifts (fun i => (z i).2) u.right g hg⟩

theorem sameImages (u : Marked Γ q z) :
    Seed.Matches Γ (fun i => motion (q i).P (q i).R) z (fun i => (q i).u) := by
  intro β Δ e r hr g t hg ht
  have a : Inclusion Γ Δ e := ⟨r,hr⟩
  exact ((h.weaken a).move (u.weaken a) g hg).equal ((h.weaken a).move (u.weaken a) t ht)

end Presented
end GI.RAM.Auxiliary.SingleExponential.Components
