module

public import Isomorphism.LogSquared.CoordinateRAM.PolarLive

@[expose] public section

/-! # A stopped polar scan leaves the entire register unchanged -/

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

open GI.LogSquared.Classical
variable [∀ i, DecidableEq (Dual (K i) (V i))]
    {r : ∀ i, List (Module.End (K i) (Dual (K i) (V i)))}
    {R : ∀ i, List (List (Module.End (K i) (Dual (K i) (V i))))}

theorem PolarRow.update (w : PolarRow Γ c b r) (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    {a₀ : ∀ i, Bool × List (Dual (K i) (V i))}
    (v : Word Γ (fun i => polarWord (c i) (b i) (a₀ i))) :
    Word Γ (fun i => polarWord (c i) (b i) (polarStep (a₀ i) (r i))) := by
  obtain ⟨flag,hs⟩ := polarUnpack v
  let P := fun i => (a₀ i).1 = true
  apply cases_word (P := P) flag
  · apply (v.reindex (@Subtype.val α P)).congr
    intro z
    rw [polarStep,ite_eq_left z.property]
    rfl
  let f := @Subtype.val α (fun i => ¬ P i)
  have u : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  apply ((w.pull u).live (hs.pull u) (hc.weaken u) (hn.weaken u)).congr
  intro z
  have eq : (false,(a₀ (f z)).2) = a₀ (f z) :=
    Prod.ext (Bool.eq_false_iff.mpr z.property).symm rfl
  rw [eq]

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
