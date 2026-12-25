module

public import Isomorphism.LogSquared.CoordinateRAM.FormList

@[expose] public section

/-! # Build and index a displayed covector list -/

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

variable {m : α → ℕ}
    {s : ∀ i, List (Dual (K i) (V i))}

theorem ofFunction (f : ∀ i, Fin (m i) → Dual (K i) (V i))
    (hm : Num Γ m) (hg : Grid Γ c (fun i r j => f i r (b i j))) :
    FormList Γ c b (fun i => List.ofFn (f i)) := by
  refine ⟨hm.congr fun _ => List.length_ofFn.symm,?_⟩
  intro β Δ e u r j hr hj
  have h := hg e u (fun z => (r z).cast List.length_ofFn) j hr hj
  apply Word.congr h
  intro z
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  rfl

theorem FormList.entries (hs : FormList Γ c b s)
    (r : ∀ i, Fin (s i).length) (hr : Num Γ (fun i => (r i).val)) :
    Entries Γ c b (fun i => (s i).get (r i)) := by
  intro β Δ e u j hj
  exact hs.grid e u (fun z => r (e z)) j (hr.weaken u) hj

theorem FormList.transport (hs : FormList Γ c b s)
    {t : ∀ i, List (Dual (K i) (V i))} (e : ∀ i, s i = t i) :
    FormList Γ c b t := (funext e : s = t) ▸ hs

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
