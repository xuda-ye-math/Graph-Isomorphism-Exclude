module

public import Isomorphism.LogSquared.CoordinateRAM.PolarWord

@[expose] public section

/-! # Execute the first successful projector or halt on the current list -/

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

theorem PolarRow.live (w : PolarRow Γ c b r) (v : FormList Γ c b s)
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n) :
    Word Γ (fun i => polarWord (c i) (b i) (polarStep (false,s i) (r i))) := by
  let P := fun i => (r i).find? (Polar.hit (s i)) = none
  have test := w.hits v hc hn
  apply cases_word (P := P)
    (Image.find_none (l := r) (q := fun i => Polar.hit (s i)) w.count test)
  · apply ((polarPack v hn true).reindex (@Subtype.val α P)).congr
    intro i
    have h : (r i.val).find? (Polar.hit (s i.val)) = none := i.property
    rw [polarStep]
    simp only [Bool.false_eq_true,↓reduceIte,h,Function.comp_apply]
  let f := @Subtype.val α (fun i => ¬ P i)
  have u : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  have good (z) : ∃ A, (r (f z)).find? (Polar.hit (s (f z))) = some A :=
    Option.ne_none_iff_exists'.mp z.property
  choose A ok using good
  have t := w.pull u
  have vs := v.pull u
  obtain ⟨j,hj,e⟩ := Image.find_some (l := fun z => r (f z))
    (q := fun z => Polar.hit (s (f z))) t.count
    (t.hits vs (hc.weaken u) (hn.weaken u)) ok
  have out := vs.map (fun z => (r (f z)).get (j z)) (w.read _ u j hj)
  apply (polarPack out (hn.weaken u) false).congr
  intro z
  rw [polarStep]
  simp only [Bool.false_eq_true,↓reduceIte,e z]
  rw [ok z]

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
