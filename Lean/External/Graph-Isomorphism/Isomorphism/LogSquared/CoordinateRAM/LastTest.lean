module

public import Isomorphism.LogSquared.CoordinateRAM.SelectForms
public import Isomorphism.LogSquared.CoordinateRAM.TestLines
public import GIReduce.LogSquared.Coordinates.LastLine

@[expose] public section

/-! # Detect duplicates by comparing two nonzero covectors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation.Affine
variable {s t : ∀ i, List (Dual (K i) (V i))}
    {x : ∀ i, Dual (K i) (V i)}

open GI.LogSquared.Classical GI.LogSquared.Classical.Twist.Data GI.LogSquared.Classical.Natural
open GI.LogSquared.Coordinates.Native.LastLine
variable [∀ i, DecidableEq (Dual (K i) (V i))]
    {fs : ∀ i, List (Dual (K i) (Dual (K i) (V i)))}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (w : FormList Γ c b s)
    (ne : ∀ i, ∀ x ∈ s i, x ≠ 0) (sep : ∀ i, Spans (K i) (fs i))
include hc hn w ne sep

theorem lineAtIndex (r j : ∀ i, Fin (s i).length)
    (hr : Num Γ (fun i => (r i).val)) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit (equalLine (fs i) ((s i).get (r i)) ((s i).get (j i)) = true)) := by
  have hx (i) := ne i _ (List.get_mem (s i) (r i))
  have hy (i) := ne i _ (List.get_mem (s i) (j i))
  apply (testLines (b := b) (f := fun i => (s i).get (r i)) (g := fun i => (s i).get (j i))
    hc hn (w.entries r hr) (w.entries j hj) hx hy).congr
  exact fun i => congrArg bit (propext (equalLine_iff (sep i) (hx i) (hy i)).symm)

theorem lastBit (r : ∀ i, Fin (s i).length) (hr : Num Γ (fun i => (r i).val)) :
    Num Γ (fun i => bit (keep (fs i) (s i) (r i) = true)) := by
  let q := fun i (j : Fin (s i).length) => (r i).val+1 ≤ j.val ∧
    equalLine (fs i) ((s i).get (r i)) ((s i).get j) = true
  have v : DigitTest Γ q := by
    intro β Δ e u j hj
    have h := (bit_isZero (((hr.weaken u).add (Num.const Δ 1)).sub hj)).congr
      (fun _ => congrArg bit (propext Nat.sub_eq_zero_iff_le))
    exact bit_and h (lineAtIndex (hc.weaken u) (hn.weaken u) (w.pull u)
      (fun z => ne (e z)) (fun z => sep (e z)) (fun z => r (e z)) j (hr.weaken u) hj)
  apply (bit_not (someDigit (q := q) w.count v)).congr
  intro i
  unfold q
  rw [← later_iff]
  simp [keep]

theorem uniqueForms :
    FormList Γ c b (fun i => uniqueLines (fs i) (s i)) := by
  refine FormList.transport (w.filterIndex hn (fun i => keep (fs i) (s i)) ?_)
    (fun i => filtered (fs i) (s i))
  intro β Δ e u r hr
  exact lastBit (hc.weaken u) (hn.weaken u) (w.pull u) (fun z => ne (e z))
    (fun z => sep (e z)) r hr

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
