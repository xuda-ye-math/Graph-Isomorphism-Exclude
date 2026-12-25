module

public import Isomorphism.LogSquared.CoordinateRAM.PointElimOperators

@[expose] public section

/-! # Close a cyclic span in the original extension basis with bounded storage -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
namespace BlockRun
variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i))
    [∀ i, DecidableEq (K i)]
open GI.RAM.Quartic.Elimination

variable {G C : α → Type} [∀ i, Group (G i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, Module (C i)ᵐᵒᵖ (V i)]
    [∀ i, IsScalarTower (K i) (C i)ᵐᵒᵖ (V i)]
    (D : ∀ i, GI.Position.Batches.Context (K i) (G i) (V i) (C i))
    (gs : ∀ i, List (G i))

theorem round_size (i : α) (v : V i) (j : ℕ) :
    let ds := (Coordinates.fromBasis (tower (b i) (c i))).tests
    (rows ds ((D i).iterated (c i) (gs i) v j)).length ≤
      capacity (p i) (n i + 1) ds.length := by
  intro ds
  apply (rows_length ds _).trans
  have le : ((D i).iterated (c i) (gs i) v j).length ≤ n i + 1 := by
    cases j with
    | zero => simp [GI.Position.Batches.Context.iterated]
    | succ j =>
      rw [GI.Position.Batches.Context.iterated]
      exact (basisRows_correct (c i) _).1.trans (Nat.le_succ _)
  exact Nat.add_le_add (Nat.add_le_add_right le _) (Nat.mul_le_mul_right _ le)

set_option maxHeartbeats 600000 in
theorem orbit (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (a : Operators (fun i => (Coordinates.fromBasis (tower (b i) (c i))).tests)
      gs (fun i g v => (D i).action.act g v) Γ)
    (v : ∀ i, V i)
    (hv : Word Γ (fun i => row (Coordinates.fromBasis (tower (b i) (c i))).tests (v i))) :
    Word Γ (fun i => rows (Coordinates.fromBasis (tower (b i) (c i))).tests
      ((D i).spanRows (c i) (gs i) (v i))) := by
  let ds := fun i => (Coordinates.fromBasis (tower (b i) (c i))).tests
  have hd := Nonunit.basis_width (fun i => tower (b i) (c i)) (hn.mul h.size)
  let l := fun i j => (D i).iterated (c i) (gs i) (v i) j
  let w := fun i j => rows (ds i) (l i j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have first : Word Γ (fun i => w i 0) := singleton (cs := ds) (x := v) hv
  have step : Word Δ (fun z => w z.1 (z.2+1)) := by
    have hw := (a.pull inc).extend (hd.weaken inc) (fun z => l z.1 z.2) (Word.input Δ none)
    exact orderedBasis (Γ := Δ) (p := fun z => p z.1) (V := fun z => V z.1)
      (K := fun z => K z.1) (b := fun z => b z.1) (n := fun z => n z.1)
      (fun z => c z.1) (h.weaken inc) (hn.weaken inc)
      (fun z => (D z.1).enlarge (gs z.1) (l z.1 z.2)) hw
  have loops := hn.add (Num.const Γ 1)
  exact Word.iterate (v := w) first loops step (capacity_num h.prime loops hd)
    (fun i j _ => round_size (b := b) c D gs i (v i) j)

end BlockRun

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
