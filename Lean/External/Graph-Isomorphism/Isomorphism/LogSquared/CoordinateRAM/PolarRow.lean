module

public import Isomorphism.LogSquared.CoordinateRAM.FormStep
public import Isomorphism.LogSquared.CoordinateRAM.FirstForm
public import GIReduce.LogSquared.Coordinates.PolarSteps

@[expose] public section

/-! # Testing a row of polar projectors on all current covectors -/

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

structure PolarRow (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (r : ∀ i, List (Module.End (K i) (Dual (K i) (V i)))) : Prop where
  count : Num Γ (fun i => (r i).length)
  read : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ (j : ∀ z, Fin (r (e z)).length), Num Δ (fun z => (j z).val) →
      Operates Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => (r (e z)).get (j z))

omit [∀ i, DecidableEq (Dual (K i) (V i))] in
theorem PolarRow.pull (w : PolarRow Γ c b r)
    {β : Type} {Δ : Context β} {e : β → α} (u : Inclusion Γ Δ e) :
    PolarRow Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => r (e z)) := by
  refine ⟨w.count.weaken u,?_⟩
  intro γ Θ d v j hj δ Ξ a o y hy η Φ f t m hm
  exact w.read _ (chain u v) j hj a o y (@hy) f t m hm

theorem PolarRow.hits (w : PolarRow Γ c b r) (v : FormList Γ c b s)
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n) :
    Num (Γ.bindFin fun i => (r i).length)
      (fun z => bit (Polar.hit (s z.1) ((r z.1).get z.2) = true)) := by
  let m := fun i => (r i).length
  have u : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have a := (v.pull u).map (fun z => (r z.1).get z.2)
    (w.read Sigma.fst u Sigma.snd (Num.finIndex Γ m))
  apply (bit_not (a.vanish (hc.weaken u) (hn.weaken u))).congr
  intro z
  simp [Polar.hit_iff]

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
