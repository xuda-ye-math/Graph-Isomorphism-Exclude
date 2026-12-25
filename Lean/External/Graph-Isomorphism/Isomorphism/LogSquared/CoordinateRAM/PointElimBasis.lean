module

public import Isomorphism.LogSquared.CoordinateRAM.PointElimStep

@[expose] public section

/-! # Compute the ordered basis over the extension in a bounded prime-field loop -/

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

variable (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (xs : ∀ i, List (V i))
    (hx : Word Γ (fun i => rows (Coordinates.fromBasis (tower (b i) (c i))).tests (xs i)))
include h hn hx

set_option maxHeartbeats 600000 in
theorem orderedBasis :
    Word Γ (fun i => rows (Coordinates.fromBasis (tower (b i) (c i))).tests
      (basisRows (c i) (xs i))) := by
  let ds := fun i => (Coordinates.fromBasis (tower (b i) (c i))).tests
  have hd := Nonunit.basis_width (fun i => tower (b i) (c i)) (hn.mul h.size)
  let v := fun i => state (ds i) (c i) (xs i)
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have start : Word Γ (fun i => v i 0) :=
    (First.Labels.writePair hx (Elimination.empty ds)).congr fun _ => (state_zero ..).symm
  have nextWord : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    let u := fun z : Σ i, Fin (n i) => initialTests (c z.1) z.2.val
    let l := fun z => retained (u z) (xs z.1)
    let t := fun z => saved (u z) (xs z.1)
    have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
    have hj : Num Δ (fun z => z.2.val) := (Num.finIndex Γ n).pull id some (fun _ _ => rfl)
    have w : Word Δ (fun z => pair (ds z.1) (l z) (t z)) := Word.input Δ none
    unfold pair at w
    have f := First.Labels.readPair w
    have a := advance (Γ := Δ) (p := fun z => p z.1) (V := fun z => V z.1)
      (K := fun z => K z.1) (b := fun z => b z.1) (n := fun z => n z.1)
      (fun z => c z.1) (h.weaken inc) (hn.weaken inc) (fun z => z.2) hj l f.1 t f.2
    exact a.congr fun z => (state_step (ds z.1) (c z.1) (xs z.1) z.2).symm
  have ca := capacity_num h.prime (Elimination.count (cs := ds) (xs := xs) hx) hd
  have cb := capacity_num h.prime hn hd
  have run := Word.iterateFin (v := v) start hn nextWord
    ((((Num.const _ 2).mul ca).add (Num.const _ 1)).add cb) (fun i j _ => state_bound (ds i) (c i) (xs i) j)
  unfold v state pair at run
  apply (First.Labels.readPair run).2.congr
  intro i
  rw [saved_last]

end BlockRun

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
