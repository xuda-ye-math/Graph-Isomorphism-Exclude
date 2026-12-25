module

public import Isomorphism.LogSquared.CoordinateRAM.QuotientView
public import Isomorphism.LogSquared.CoordinateRAM.Binomial
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Recognition

@[expose] public section

/-! # Compute the exact order in binary before applying the small-factor bound -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.Large.Linear.Engine.Order (binary_order)
open GI.Height.Compute GI.Vector.Affine.Search

variable (v : α → Atom.View) (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    {T : α → Type} [∀ i, Group (T i)]
    (φ : ∀ i, (v i).G →* T i) (hφ : ∀ i, Function.Surjective (φ i))
    (t : ∀ i, List (v i).G) (ht : ∀ i, listGroup (t i) = (φ i).ker)
    (hn : Num Γ (fun i => (v i).n)) (hg : Shown Γ v s) (hu : Shown Γ v t)

include hs hφ ht hn hg hu
theorem quotientOrder : Word Γ (fun i => Binary.code (Nat.card (T i))) := by
  apply (Binary.div (binary_order v s hn hg) (binary_order v t hn hu)).congr
  intro i
  have : Finite (v i).G := Finite.of_injective _ (v i).faithful
  have e : Nat.card (φ i).range = Nat.card (T i) := by
    rw [MonoidHom.range_eq_top.mpr (hφ i),Subgroup.card_top]
  rw [(v i).D.order_eq,(v i).D.order_eq,hs,ht,Subgroup.card_top,
    ← (φ i).ker.card_mul_index,Nat.mul_div_cancel_left _ Nat.card_pos,
    Subgroup.index_ker,e]

omit hs hφ ht hn hg hu in
theorem letterAllowance {d : α → ℕ} (hp : Num Γ (fun i => (Scales.mk (d i)).P)) :
    ∃ b : α → ℕ, Num Γ b ∧ ∀ i, 2 ^ GI.Vector.Affine.Frame.Chief.letterCut (d i) ≤ b i := by
  unfold GI.Vector.Affine.Frame.Chief.letterCut
  generalize 17408 = k
  refine ⟨_,Cap.fixed_power (hp.add (Num.const Γ Scales.vectorPadSeed.P)) k,?_⟩
  intro i
  have hu : (Scales.mk (d i)).vectorPad.P ≤ (Scales.mk (d i)).P + Scales.vectorPadSeed.P := by
    rcases (Scales.mk (d i)).vectorPad_cases with h|h
    · rw [h]; exact Nat.le_add_right _ _
    · rw [h]; exact Nat.le_add_left _ _
  rw [Nat.mul_comm k,pow_mul]
  exact Nat.pow_le_pow_left hu k

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
