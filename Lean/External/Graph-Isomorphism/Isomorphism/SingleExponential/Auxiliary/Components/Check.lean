module

public import Isomorphism.SingleExponential.Auxiliary.Components.Regular

@[expose] public section

/-!
# Computing a prescribed comparison in ambient coordinates

Read the returned regular operators at the algebra identity.
The shift used for the destination and the one restored to the
witnesses use the same two evaluated lifts.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM
open GI.Auxiliary.SingleExponential.Components.Multipliers MulOpposite
open GI.Auxiliary.Projection

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]

namespace Presented

variable (h : Presented Γ q) (g : ∀ i, G i)
    (hg : Scan.Table Γ (fun i => (q i).u (g i)))
include h hg

theorem pull (y : ∀ i, W i) (hy : Word Γ (fun i => vector (q i).ambient.2 (y i))) :
    Word Γ (fun i => vector (q i).ambient.2 ((q i).pulled (y i) (g i))) := by
  have hp := BasisRAM.inverse h.algebra (fun i => (q i).evaluated (q i).P (g i))
    (h.evaluated _ h.pLifts g hg)
  have hr := h.evaluated _ h.rLifts g hg
  exact h.algebra.mul _ _ (h.algebra.mul _ _ hr hy) hp

theorem physicalPair (v : ∀ i, (q i).Corrections)
    (hp : Word Γ (fun i => vector (q i).rightBasis.2 (v i).1.val))
    (hr : Word Γ (fun i => vector (q i).leftBasis.2 (v i).2.val)) :
    Word Γ (fun i => pairCode (q i).ambient.2 (q i).ambient.2
      (some ((q i).physicalPair (g i) (v i)))) := by
  have a := h.toView.rightRegular.includeValue _ hp
  have b := h.toView.leftRegular.includeValue _ hr
  have u := h.space.target.eval _ a _ h.algebra.one
  have t := h.space.target.eval _ b _ h.algebra.one
  have r := BasisRAM.inverse h.algebra (fun i => leftValue (q i).R.coeff (v i).2) t
  have x := h.algebra.mul _ _ u (h.evaluated _ h.pLifts g hg)
  have y := h.algebra.mul _ _ r (h.evaluated _ h.rLifts g hg)
  exact (Word.bit Γ true).append (Double.join_word x y)

theorem mapPair (z : ∀ i, Option (q i).Corrections)
    (c : Word Γ (fun i => pairCode (q i).rightBasis.2 (q i).leftBasis.2 (z i))) :
    Word Γ (fun i => pairCode (q i).ambient.2 (q i).ambient.2
      ((z i).map ((q i).physicalPair (g i)))) := by
  apply cases_word (P := fun i => (z i).isSome = true) (pair_present c)
  · let e := @Subtype.val α fun i => (z i).isSome = true
    choose v hv using fun i : {i // (z i).isSome = true} => Option.isSome_iff_exists.mp i.property
    obtain ⟨a,b⟩ := pair_values (c.reindex e) v hv
    apply ((h.reindex e).physicalPair (fun i => g (e i)) (Word.reindex hg e) v a b).congr
    intro i
    change _ = pairCode _ _ ((z (e i)).map _)
    rw [hv i]
    rfl
  · let e := @Subtype.val α fun i => ¬(z i).isSome = true
    apply (Word.bit _ false).congr
    intro i
    have eq : z (e i) = none := Option.not_isSome_iff_eq_none.mp i.property
    change _ = pairCode _ _ ((z (e i)).map _)
    rw [eq]
    rfl

theorem check (x y : ∀ i, W i)
    (hx : Word Γ (fun i => vector (q i).ambient.2 (x i)))
    (hy : Word Γ (fun i => vector (q i).ambient.2 (y i))) :
    Word Γ (fun i => pairCode (q i).ambient.2 (q i).ambient.2
      ((q i).check (x i) (y i) (g i))) :=
  h.mapPair g hg _ (h.toView.correct x _ hx (h.pull g hg y hy))

theorem passes (x y : ∀ i, W i)
    (hx : Word Γ (fun i => vector (q i).ambient.2 (x i)))
    (hy : Word Γ (fun i => vector (q i).ambient.2 (y i))) :
    Num Γ (fun i => bit (g i ∈ solutions (q i).P (q i).R (x i) (y i))) :=
  (pair_present (h.check g hg x y hx hy)).congr fun i =>
    congrArg bit (propext ((q i).check_iff (x i) (y i) (g i)))

end Presented
end GI.RAM.Auxiliary.SingleExponential.Components
