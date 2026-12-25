module

public import Isomorphism.LogSquared.FrameRAM.GradePowers
public import Isomorphism.LogSquared.CoordinateRAM.PointElimOperators
public import GIMachine.Quartic.Elimination.Suffix

@[expose] public section

/-! # Compute any radical stage with bounded intermediate matrices -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Wide.Wire.CoordinatePlay
open BasisRAM GI.RAM.Quartic.Elimination
namespace Powers
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A V : α → Type} [∀ i, Ring (A i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, Module (A i) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)} {r : ∀ i, List (A i)}
    (h : Shown Γ b)
    (a : BlockRun.Operators (fun i => (axes (b i)).tests) r (fun _ t v => t • v) Γ)
include h a

theorem step (vs : ∀ i, List (V i)) (hv : Word Γ (fun i => matrix (b i) (vs i))) :
    Word Γ (fun i => matrix (b i) (basisRows (b i) (images (r i) (vs i)))) := by
  have full := a.extend h.width vs hv
  have len := Elimination.count (cs := fun i => (axes (b i)).tests) (xs := vs) hv
  have tail := drop_rows (cs := fun i => (axes (b i)).tests)
    (xs := fun i => vs i ++ images (r i) (vs i)) h.width full len
  have d := tail.congr (g := fun i => matrix (b i) (images (r i) (vs i))) fun i => by
    rw [List.drop_left]
  exact Elimination.echelon (fun i => (axes (b i)).tests)
    (fun i => images (r i) (vs i)) h.prime h.width d

theorem run {j : α → ℕ} (hj : Num Γ j) :
    Word Γ (fun i => matrix (b i) (level (r i) (b i) (j i))) := by
  let w := fun i k => matrix (b i) (level (r i) (b i) k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  exact Word.iterate (v := w) h.basis hj
    (step (h.weaken inc) (a.pull inc) (fun z => level (r z.1) (b z.1) z.2)
      (Word.input Δ none)) (capacity_num h.prime h.size h.width)
    (fun i k _ => space (r i) (b i) k)

end Powers

end GI.LogSquared.FrameRAM
end
