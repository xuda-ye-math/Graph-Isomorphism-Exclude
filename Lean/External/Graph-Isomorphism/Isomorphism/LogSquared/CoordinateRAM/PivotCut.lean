module

public import Isomorphism.LogSquared.CoordinateRAM.PivotHit

@[expose] public section

/-! # Perform the prescribed pivot operation, including the vacuous branch -/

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
include hc hn hf w

theorem pivotMap (hit : ∀ i, pivot (f i) (s i) = some (x i)) :
    FormList Γ c b (fun i => (s i).map (removeAt (f i) (x i))) := by
  have vx : Entries Γ c b x := by
    intro β Δ e u j hj
    exact pivotEntries hc hn (@hf) w hit e u j hj
  apply w.map
  intro β Δ e u y hy γ Θ a v k hk
  exact removeForm (c := fun z => c (e z)) (b := fun z => b (e z))
    (f := fun z => f (e z)) (x := fun z => x (e z)) (y := y)
    (hc.weaken u) (hn.weaken u) (hf.weaken u) (vx.weaken u) (@hy) a v k hk

theorem pivotCut :
    FormList Γ c b (fun i => cut (f i) (s i)) := by
  let P := fun i => pivot (f i) (s i) = none
  apply unpack
  apply cases_word (P := P) (noPivot hc hn (@hf) w)
  · apply (Word.reindex (w.pack hn) (@Subtype.val α P)).congr
    intro i
    have h : cut (f i.val) (s i.val) = s i.val := by rw [GI.LogSquared.Classical.Twist.Data.cut,i.property]
    exact congrArg (listWord (c i.val) (b i.val)) h.symm
  · let l := @Subtype.val α (fun i => ¬P i)
    have u : Inclusion Γ (Γ.reindex l) l := ⟨id,fun _ _ => rfl⟩
    choose y ey using fun z : {i // ¬P i} =>
      Option.ne_none_iff_exists'.mp (show pivot (f (l z)) (s (l z)) ≠ none from z.property)
    have r := pivotMap (c := fun z => c (l z)) (b := fun z => b (l z))
      (f := fun z => f (l z)) (x := y)
      (hc.weaken u) (hn.weaken u) (hf.weaken u) (w.pull u) ey
    apply (r.pack (hn.weaken u)).congr
    intro z
    have h : cut (f (l z)) (s (l z)) = (s (l z)).map (removeAt (f (l z)) (y z)) := by
      rw [GI.LogSquared.Classical.Twist.Data.cut,ey z]
    exact congrArg (listWord (c (l z)) (b (l z))) h.symm

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
