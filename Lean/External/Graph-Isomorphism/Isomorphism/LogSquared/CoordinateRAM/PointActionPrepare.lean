module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionPairs

@[expose] public section

/-! # Prepare every positive grid from digit-level local queries -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

variable {X : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {W : ∀ i, X i → Type} [∀ i x, AddCommGroup (W i x)] [∀ i x, Module (K i) (W i x)]
    {w : ∀ i, X i → ℕ} (B : ∀ i x, Basis (Fin (w i x)) (K i) (W i x))
    {m : α → ℕ} (d : ∀ i, Basis (Fin (m i)) (K i) (⨂[K i] x, W i x))
    {l : ∀ i, List (X i)} (hl : ∀ i, Listing (l i))

variable {H : α → Type} [∀ i, Group (H i)]
    (M : ∀ i, TensorMotion (K i) (W i) (H i)) (g : ∀ i, H i)

structure Queries (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) : Prop where
  widths : Radix.Entries (Γ := Γ) w l
  pairs : Pairs B d hl Γ b
  sources : Sources hl M g Γ
  matrices : Local B hl M g Γ b

theorem fromQueries [∀ i x, NeZero (w i x)] (hm : Num Γ m) (hs : Num Γ (fun i => (l i).length))
    (q : Queries B d hl M g Γ b) : Chart B d hl M g Γ b := by
  exact ⟨q.widths,Or.inl (unitsFromPairs B d hl hm hs q.widths q.pairs),q.sources,q.matrices⟩

def Prepared (z : ∀ i, Grid (K i)) (Γ : Formula.Context α)
    (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) : Prop :=
  Queries (fun i => (z i).active) (fun i => (z i).basis) (fun i => (z i).hl)
    (fun i => (z i).M) (fun i => (z i).g) Γ b

theorem inputsOfPositive (z : ∀ i, Grid (K i))
    (hm : Num Γ (fun i => (z i).m)) (hs : Num Γ (fun i => (z i).l.length))
    (q : let u := @Subtype.val α (fun i => (z i).m ≠ 0)
         Prepared (fun i => z (u i)) (Γ.reindex u) (fun i => b (u i))) : Inputs z Γ b := by
  let u := @Subtype.val α (fun i => (z i).m ≠ 0)
  let _ : ∀ i x, NeZero ((z (u i)).width x) :=
    fun i => positiveWidth (z (u i)).active (z (u i)).basis i.property
  exact fromQueries (fun i => (z (u i)).active) (fun i => (z (u i)).basis)
    (fun i => (z (u i)).hl) (fun i => (z (u i)).M) (fun i => (z (u i)).g)
    (hm.reindex u) (hs.reindex u) q

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
