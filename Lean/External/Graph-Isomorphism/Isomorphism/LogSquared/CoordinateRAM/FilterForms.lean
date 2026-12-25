module

public import Isomorphism.LogSquared.CoordinateRAM.SolveForms
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Filter

@[expose] public section

/-! # Filter by index while preserving order and repeated entries -/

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

open GI.RAM.First.Quartic.Inflation.Affine.Mixed

theorem FormList.filterIndex (w : FormList Γ c b s) (hn : Num Γ n)
    (P : ∀ i, Fin (s i).length → Bool)
    (test : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ j : ∀ z, Fin (s (e z)).length, Num Δ (fun z => (j z).val) →
        Num Δ (fun z => bit (P (e z) (j z) = true))) :
    FormList Γ c b (fun i => ((List.finRange (s i).length).filter (P i)).map (s i).get) := by
  let l := fun i => List.finRange (s i).length
  let f := fun i => formWord (c i) (b i) ∘ (s i).get
  have v : Archive.Visible Γ f l := by
    have h : Archive.Visible Γ (fun i => formWord (c i) (b i)) s := w.pack hn
    apply Archive.Records.congr h
    intro i
    simp only [l,f,← List.map_map,List.map_get_finRange]
  let m := fun i => (l i).length
  have u : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have h := v.filter P (test Sigma.fst u (fun z => (l z.1).get z.2)
    ((Num.finIndex Γ m).congr fun z => by simp [l,List.get_eq_getElem]))
  apply unpack
  apply Archive.Records.congr h
  intro i
  rw [List.map_map]

open GI.LogSquared.Classical.Twist.Data GI.LogSquared.Coordinates.Native.Constraints
variable [∀ i, DecidableEq (K i)] {fs : ∀ i, List (Dual (K i) (Dual (K i) (V i)))}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (w : FormList Γ c b s)
    (hf : FormList Γ c (fun i => (b i).dualBasis) fs)
include hc hn w hf

theorem selectRows : FormList Γ c (fun i => (b i).dualBasis)
    (fun i => selectForms (s i) (fs i)) := by
  refine FormList.transport (hf.filterIndex hn (fun i => useful (s i) (fs i)) ?_)
    (fun i => picks_eq (s i) (fs i))
  intro β Δ e u j hj
  exact usefulBit (b := fun i => b (e i)) (hc.weaken u) (hn.weaken u)
    (w.pull u) (hf.pull u) j hj

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
