module

public import Isomorphism.LogSquared.CoordinateRAM.PolarUpdate

@[expose] public section

/-! # Bound the polar scan by the original covector array plus two bits -/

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

structure PolarRows (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (R : ∀ i, List (List (Module.End (K i) (Dual (K i) (V i))))) : Prop where
  count : Num Γ (fun i => (R i).length)
  read : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ (j : ∀ z, Fin (R (e z)).length), Num Δ (fun z => (j z).val) →
      PolarRow Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => (R (e z)).get (j z))

theorem PolarRows.run (w : PolarRows Γ c b R) (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (v : FormList Γ c b s) :
    FormList Γ c b (fun i => Polar.scan (R i) (s i)) := by
  let m := fun i => (R i).length
  let f := fun i j => polarPrefix (s i) (R i) j
  let l := fun i j => polarWord (c i) (b i) (f i j)
  let Δ := (Γ.bindFin m).adjoin (fun z => l z.1 z.2.val)
  have u : Inclusion Γ Δ Sigma.fst := ⟨fun i => some (some i),fun _ _ => rfl⟩
  have a : Inclusion (Γ.bindFin m) Δ id := ⟨some,fun _ _ => rfl⟩
  have input : Word Δ (fun z => l z.1 z.2.val) := Word.input Δ none
  have row := w.read Sigma.fst u Sigma.snd ((Num.finIndex Γ m).weaken a)
  have step : Word Δ (fun z => l z.1 (z.2.val+1)) := by
    apply (row.update (hc.weaken u) (hn.weaken u)
      (a₀ := fun z => f z.1 z.2.val) input).congr
    intro z
    exact congrArg (polarWord (c z.1) (b z.1)) (polarNext (s z.1) (R z.1) z.2).symm
  have width := (hc.width.add (Num.const Γ 1)).add (hc.width.mul hc.prime)
  have size := (Num.const Γ 2).add (tapeNum v.count (tapeNum hn width))
  have out : Word Γ (fun i => l i (m i)) := by
    refine Word.iterateFin (v := l) (N := m) (polarPack v hn false) w.count step size ?_
    intro i j _
    have h := polarLength (c := c) (b := b) (a₀ := fun i => polarPrefix (s i) (R i) j) i
    rw [polarSize] at h
    exact h
  exact (polarUnpack (c := c) (b := b) (a₀ := fun i => f i (m i)) out).2.transport
    fun i => polarEnd (s i) (R i)

theorem PolarRows.seed (w : PolarRows Γ c b R) (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (v : FormList Γ c b s) :
    Entries Γ c b (fun i => firstSurvivor (Polar.scan (R i) (s i))) := by
  intro β Δ e u j hj
  exact (w.run hc hn v).firstValue hc hn e u j hj

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
