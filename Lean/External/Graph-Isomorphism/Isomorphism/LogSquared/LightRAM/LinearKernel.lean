module

public import Isomorphism.LogSquared.LightRAM.LinearProject

@[expose] public section

/-! # Execute the whole ordered list of extension-linear kernel tests -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
open GI.LogSquared.Wide.Wire.CoordinatePlay
namespace LinearTests
open BlockRun
variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i))
    [∀ i, DecidableEq (K i)]
open GI.RAM.Quartic.Elimination


def Family (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (gs : ∀ i, List (V i →ₗ[K i] K i)) (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (gs (e i)).length, Num Δ (fun i => (j i).val) →
      Reads (fun i => c (e i)) (fun i => b (e i)) (fun i => (gs (e i)).get (j i)) Δ

private theorem bound {p : ℕ} [Fact p.Prime] {V K : Type} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module (ZMod p) V] [Module K V]
    (ds : List (V →ₗ[ZMod p] ZMod p)) (gs : List (V →ₗ[K] K)) (xs : List V) :
    (Elimination.rows ds (retained gs xs)).length ≤ Elimination.capacity p xs.length ds.length := by
  simpa only [BlockRun.retained_length] using Elimination.rows_length ds (retained gs xs)

set_option maxHeartbeats 650000 in
theorem run (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (gs : ∀ i, List (V i →ₗ[K i] K i)) (hm : Num Γ (fun i => (gs i).length))
    (test : Family c b gs Γ)
    (xs : ∀ i, List (V i))
    (hx : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i) (c i))).tests (xs i))) :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i) (c i))).tests
      (retained (gs i) (xs i))) := by
  let ds := fun i => (Coordinates.fromBasis (tower (b i) (c i))).tests
  have hd := Nonunit.basis_width (fun i => tower (b i) (c i)) (hn.mul h.size)
  let m := fun i => (gs i).length
  let v := fun i j => Elimination.rows (ds i) (retained ((gs i).take j) (xs i))
  let Δ := (Γ.bindFin m).adjoin (fun z => v z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have initial : Word Γ (fun i => v i 0) := hx
  have step : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    have hj : Num Δ (fun z => z.2.val) := (Num.finIndex Γ m).pull id some (fun _ _ => rfl)
    have hp := project (Γ := Δ) (p := fun z => p z.1) (n := fun z => n z.1)
      (k := fun z => k z.1) (V := fun z => V z.1) (K := fun z => K z.1)
      (b := fun z => b z.1) (fun z => c z.1)
      (h.weaken inc) (hn.weaken inc) (fun z => (gs z.1).get z.2)
      (test (Δ := Δ) (e := Sigma.fst) inc (fun z => z.2) hj)
      (fun z => retained ((gs z.1).take z.2.val) (xs z.1)) (Word.input Δ none)
    apply hp.congr
    intro z
    dsimp only [v]
    rw [List.take_succ_eq_append_getElem z.2.isLt,BlockRun.retained_snoc]
    rfl
  have size := Elimination.count (cs := ds) (xs := xs) hx
  have w := Word.iterateFin (v := v) initial hm step (Elimination.capacity_num h.prime size hd)
    (fun i j _ => bound (ds i) ((gs i).take j) (xs i))
  apply w.congr
  intro i
  dsimp only [v,m]
  rw [List.take_length]

end LinearTests

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
