module

public import Isomorphism.LogSquared.CoordinateRAM.FormLength
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-! # Execute length-preserving scans with a single bounded register for the list -/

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

theorem FormList.retain (w : FormList Γ c b s) (v : FormList Γ c b t)
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    [∀ i, Decidable (∀ y ∈ t i, y = 0)] :
    FormList Γ c b (fun i => if ∀ y ∈ t i, y = 0 then s i else t i) := by
  let P := fun i => ∀ y ∈ t i, y = 0
  apply unpack
  apply cases_word (P := P) (v.vanish hc hn)
  · apply (Word.reindex (w.pack hn) (@Subtype.val α P)).congr
    intro i
    exact congrArg (listWord (c i.val) (b i.val)) (ite_eq_left i.property).symm
  · apply (Word.reindex (v.pack hn) (@Subtype.val α (fun i => ¬ P i))).congr
    intro i
    exact congrArg (listWord (c i.val) (b i.val)) (ite_eq_right i.property).symm

theorem sweep (hc : Nonunit.Visible Γ c) (hn : Num Γ n) {m : α → ℕ} (hm : Num Γ m)
    (f : ∀ i, ℕ → List (Dual (K i) (V i)))
    (start : FormList Γ c b (fun i => f i 0))
    (len : ∀ i j, j ≤ m i → (f i j).length = (f i 0).length)
    (step : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ j : ∀ z, Fin (m (e z)), Num Δ (fun z => (j z).val) →
        FormList Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => f (e z) (j z).val) →
        FormList Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => f (e z) ((j z).val+1))) :
    FormList Γ c b (fun i => f i (m i)) := by
  let v := fun i j => listWord (c i) (b i) (f i j)
  let Δ := (Γ.bindFin m).adjoin (fun z => v z.1 z.2.val)
  have u : Inclusion Γ Δ Sigma.fst := ⟨fun i => some (some i),fun _ _ => rfl⟩
  have r : Inclusion (Γ.bindFin m) Δ id := ⟨some,fun _ _ => rfl⟩
  have input : Word Δ (fun z => listWord (c z.1) (b z.1) (f z.1 z.2.val)) :=
    Word.input Δ none
  have w := step Sigma.fst u Sigma.snd ((Num.finIndex Γ m).weaken r)
    (unpack (Γ := Δ) (p := fun z => p z.1) (n := fun z => n z.1)
      (k := fun z => k z.1) (K := fun z => K z.1) (V := fun z => V z.1)
      (c := fun z => c z.1) (b := fun z => b z.1) (s := fun z => f z.1 z.2.val) input)
  have width := (hc.width.add (Num.const Γ 1)).add (hc.width.mul hc.prime)
  apply unpack
  refine Word.iterateFin (N := m) (v := v) (start.pack hn) hm (w.pack (hn.weaken u))
    (tapeNum start.count (tapeNum hn width)) ?_
  intro i j hj
  have h := listLength (c := c) (b := b) (s := fun i => f i j) i
  rw [len i j hj] at h
  exact h

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
