module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionPositive

@[expose] public section

/-! # Separate empty rows before constructing any nonzero mixed-radix widths -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

variable {X : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {W : ∀ i, X i → Type} [∀ i x, AddCommGroup (W i x)] [∀ i x, Module (K i) (W i x)]
    {w : ∀ i, X i → ℕ} (B : ∀ i x, Basis (Fin (w i x)) (K i) (W i x))
    {m : α → ℕ} (d : ∀ i, Basis (Fin (m i)) (K i) (⨂[K i] x, W i x))
    {l : ∀ i, List (X i)} (hl : ∀ i, Listing (l i))

variable {H : α → Type} [∀ i, Group (H i)]
    (M : ∀ i, TensorMotion (K i) (W i) (H i)) (g : ∀ i, H i)

def Needed (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) : Prop :=
  let u := @Subtype.val α (fun i => m i ≠ 0)
  let _ : ∀ i x, NeZero (w (u i) x) :=
    fun i => positiveWidth (B (u i)) (d (u i)) i.property
  Chart (fun i => B (u i)) (fun i => d (u i)) (fun i => hl (u i))
    (fun i => M (u i)) (fun i => g (u i)) (Γ.reindex u) (fun i => b (u i))

theorem execute (h : Nonunit.Visible Γ b) (hm : Num Γ m)
    (hs : Num Γ (fun i => (l i).length)) (c : Needed B d hl M g Γ b)
    (v : ∀ i, ⨂[K i] j, W i j)
    (hv : Word Γ (fun i => JobTape.restrictedRow (b i) (d i) (v i))) :
    Word Γ (fun i => JobTape.restrictedRow (b i) (d i) ((M i).operator (g i) (v i))) := by
  apply cases_word (bit_isZero hm)
  · apply (hv.reindex (@Subtype.val α (fun i => m i = 0))).congr
    intro i
    apply congrArg (JobTape.restrictedRow (b i.val) (d i.val))
    apply (d i.val).ext_elem
    exact fun j => (Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt i.property)).elim
  · let u := @Subtype.val α (fun i => m i ≠ 0)
    have inc : Inclusion Γ (Γ.reindex u) u := ⟨id,fun _ _ => rfl⟩
    let _ : ∀ i x, NeZero (w (u i) x) :=
      fun i => positiveWidth (B (u i)) (d (u i)) i.property
    exact evaluateChart (fun i => B (u i)) (fun i => d (u i)) (fun i => hl (u i))
      (fun i => M (u i)) (fun i => g (u i)) (h.weaken inc) (hm.weaken inc)
      (hs.weaken inc) c (fun i => v (u i)) (hv.weaken inc)

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
