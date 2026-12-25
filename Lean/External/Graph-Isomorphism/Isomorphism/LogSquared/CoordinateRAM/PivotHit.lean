module

public import Isomorphism.LogSquared.CoordinateRAM.EquationValue

@[expose] public section

/-! # Determine the first effective pivot of a displayed constraint -/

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

open GI.LogSquared.Classical.Twist.Data
variable {f : ∀ i, Dual (K i) (Dual (K i) (V i))}
    {y : ∀ i, Dual (K i) (V i)}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (hf : Entries Γ c (fun i => (b i).dualBasis) f)

variable [∀ i, DecidableEq (K i)] (w : FormList Γ c b s)
include hc in
theorem scalarTest {z : ∀ i, K i} (h : Scalar Γ c z) :
    Num Γ (fun i => bit (decide (z i ≠ 0) = true)) := by
  apply (bit_not (Principal.equal_num h hc.zero)).congr
  intro i
  have inj : Function.Injective (row (Coordinates.fromBasis (c i)).tests) :=
    Codec.nat.list.injective.comp (values_injective (Coordinates.fromBasis (c i)))
  simp only [inj.eq_iff,decide_eq_true_eq,ne_eq]

include hc hn hf w

theorem pivotTest :
    Num (Γ.bindFin fun i => (s i).length)
      (fun z => bit (decide (f z.1 ((s z.1).get z.2) ≠ 0) = true)) := by
  let m := fun i => (s i).length
  have u : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have vx : Entries (Γ.bindFin m) (fun z => c z.1) (fun z => b z.1)
      (fun z => (s z.1).get z.2) := by
    intro β Δ e v r hr
    exact w.grid _ (chain u v) (fun z => (e z).2) r ((Num.finIndex Γ m).weaken v) hr
  have hw : Entries (Γ.bindFin m) (fun z => c z.1) (fun z => (b z.1).dualBasis)
      (fun z => f z.1) := by
    intro β Δ e v j hj
    exact hf _ (chain u v) j hj
  have hz := evaluateForm (Γ := Γ.bindFin m) (c := fun z => c z.1)
    (K := fun z => K z.1) (V := fun z => V z.1) (x := fun z => (s z.1).get z.2) (b := fun z => b z.1) (f := fun z => f z.1)
    (hc.weaken u) (hn.weaken u) (@hw) (@vx)
  exact scalarTest (z := fun z => f z.1 ((s z.1).get z.2)) (hc.weaken u) hz

theorem noPivot :
    Num Γ (fun i => bit (pivot (f i) (s i) = none)) :=
  Image.find_none (l := s) (q := fun i y => decide (f i y ≠ 0)) w.count
    (pivotTest hc hn (@hf) w)

theorem pivotEntries (hit : ∀ i, pivot (f i) (s i) = some (x i)) :
    Entries Γ c b x := by
  obtain ⟨r,hr,he⟩ := Image.find_some (l := s) (q := fun i y => decide (f i y ≠ 0))
    w.count (pivotTest hc hn (@hf) w) hit
  rw [← (show (fun i => (s i).get (r i)) = x from funext he)]
  intro β Δ e u j hj
  exact w.grid e u (fun z => r (e z)) j (hr.weaken u) hj

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
