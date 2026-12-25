module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Lists

@[expose] public section

/-!
# Transport of ordered lists along displayed linear maps

For an injective map the displayed images of an ordered list
determine its ordered preimages, including repeated entries.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

namespace Map

variable {α : Type} {Γ : Formula.Context α}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {m : α → ℕ} {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (W i)}
    {T : ∀ i, V i →ₗ[ZMod (p i)] W i} (h : Map Γ b c T)
include h

theorem pushRows (l : ∀ i, List (V i)) (hl : Word Γ (fun i => matrix (b i) (l i))) :
    Word Γ (fun i => matrix (c i) ((l i).map (T i))) :=
  list_map (f := fun i => (T i)) (Elimination.count hl)
    ((h.liftFin _).apply _ (h.source.entries hl))

theorem pullRows (hi : ∀ i, Function.Injective (T i)) (l : ∀ i, List (V i))
    (hl : Word Γ (fun i => matrix (c i) ((l i).map (T i)))) :
    Word Γ (fun i => matrix (b i) (l i)) := by
  let d := fun i => (l i).length
  have hd : Num Γ d := (Elimination.count hl).congr fun _ => List.length_map _
  refine list_rows (b := b) (r := l) hd ?_
  refine (h.liftFin d).back (fun z => hi z.1) (fun z => (l z.1).get z.2) ?_
  have go := (h.target.liftFin d).image (X := fun z => V z.1) (l := fun z => l z.1)
    (fun z x => T z.1 x) (hl.liftFin d) (fun z => z.2) (Num.finIndex Γ d)
  exact go

variable {r : α → ℕ} {U : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod (p i)) (U i)]
    {a : ∀ i, Basis (Fin (r i)) (ZMod (p i)) (U i)}
    {S : ∀ i, W i →ₗ[ZMod (p i)] U i}

theorem thenMap (k : Map Γ c a S) : Map Γ b a (fun i => (S i).comp (T i)) := by
  refine ⟨h.source,k.target,(k.pushRows _ h.images).congr ?_⟩
  intro i
  rw [List.map_map]
  rfl

end Map

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
