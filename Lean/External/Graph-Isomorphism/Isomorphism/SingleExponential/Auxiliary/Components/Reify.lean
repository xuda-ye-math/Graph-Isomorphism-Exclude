module

public import Isomorphism.SingleExponential.Auxiliary.Components.Project
public import Isomorphism.SingleExponential.Auxiliary.Components.Entries
public import GIMachine.Quartic.Affine.Operators.Constants
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Physical data of a fixed rectangle

The ordered labels are compressed on the original faithful letters.
For each surviving label the evaluator recovers both matrix lifts
from the comparison. The three spaces and the translated vectors
stay in the original ambient coordinates.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]

namespace Presented

variable (h : Presented Γ q)
include h

theorem install {H : α → Type} [∀ i, Group (H i)] [∀ i, DecidableEq (H i)]
    (f : ∀ i, H i →* G i) (z : ∀ i, (q i).Address)
    (hk : ∀ i a, (motion (q i).P (q i).R).act (z i) (f i a) = z i)
    (hf : ∀ i, Function.Injective (f i)) (l : ∀ i, List (H i)) (hl : ∀ i, listGroup (l i) = ⊤)
    (x y : ∀ i, (q i).space (z i)) (pos : ∀ i, 0 < ((q i).vb (z i)).1)
    (u : Marked Γ q z)
    (labels : PermList Γ (fun i => (l i).map fun t => (q i).u (f i t)))
    (hx : Word Γ (fun i => vector (q i).ambient.2 (x i).val))
    (hy : Word Γ (fun i => vector (q i).ambient.2 (y i).val)) :
    Read Γ (fun i => (q i).install (f i) (z i) (hk i) (hf i) (l i) (hl i)
      (x i) (y i) (pos i)) := by
  let e := fun i => (q i).install (f i) (z i) (hk i) (hf i) (l i) (hl i)
    (x i) (y i) (pos i)
  have short : PermList Γ (fun i => (e i).listed.map (e i).u) := by
    apply Word.congr (labels.compressed h.degree)
    intro i
    exact congrArg (Codec.permutation _).list.put
      (Window.compress_map (e i).u (e i).faithful (e i).read.D.correct groupMember_spec _)
  refine ⟨h.algebra.prime,h.algebra.table_word,hx,hy,?_,?_,?_,?_,?_,short,?_,?_⟩
  · exact (u.rectangle h.toView).images.congr fun i => columns_eq _ _ _
  · exact (u.columns h.toView).images.congr fun i => columns_eq _ _ _
  · exact (u.rows h.toView).images.congr fun i => columns_eq _ _ _
  · exact h.first.images.congr fun i => columns_eq _ _ _
  · exact h.second.images.congr fun i => columns_eq _ _ _
  · exact h.evaluations _ h.pLifts (fun i => (e i).listed) (fun i => f i) short
  · exact h.evaluations _ h.rLifts (fun i => (e i).listed) (fun i => f i) short

variable [∀ i, DecidableEq (W i)]

variable (o : ∀ i, (q i).Orbit) (j k : ∀ i, (o i).Index)

theorem destination (u : Marked Γ q (fun i => (o i).addr (k i)))
    (ht : Scan.Table Γ (fun i => (q i).u ((q i).transporter (o i) (j i) (k i)))) :
    Word Γ (fun i => vector (q i).ambient.2
      ((q i).destination (o i) (j i) (k i)).val) := by
  let g := fun i => (q i).transporter (o i) (j i) (k i)
  have hp := BasisRAM.inverse h.algebra (fun i => (q i).evaluated (q i).P (g i))
    (h.evaluated _ h.pLifts g ht)
  have hr := h.evaluated _ h.rLifts g ht
  exact h.algebra.mul _ _ (h.algebra.mul _ _ hr (u.cut h.toView _ h.target)) hp

end Presented
end GI.RAM.Auxiliary.SingleExponential.Components
