module

public import Isomorphism.LogSquared.LightRAM.RowReduce

@[expose] public section

/-! # Clear one arbitrary extension-linear test on a prime-field tape -/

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

def Reads (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (g : ∀ i, V i →ₗ[K i] K i) (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ y : ∀ i, V (e i), Word Δ (fun i => Elimination.row
      (Coordinates.fromBasis (tower (b (e i)) (c (e i)))).tests (y i)) →
    Word Δ (fun i => Elimination.row (Coordinates.fromBasis (b (e i))).tests (g (e i) (y i)))

variable (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (g : ∀ i, V i →ₗ[K i] K i) (hg : Reads c b g Γ)
    (xs : ∀ i, List (V i))
    (hx : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i) (c i))).tests (xs i)))
include h hn hg hx

set_option maxHeartbeats 600000 in
theorem clearColumn (y : ∀ i, V i)
    (hy : Word Γ (fun i => Elimination.row (Coordinates.fromBasis (tower (b i) (c i))).tests (y i)))
    (he : ∀ i, pivot (xs i) (g i) = some (y i)) :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i) (c i))).tests
      (projectRows (g i) (xs i))) := by
  let ds := fun i => (Coordinates.fromBasis (tower (b i) (c i))).tests
  let m := fun i => (xs i).length
  let a := fun i => g i (y i)
  have ha := hg (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ y hy
  have hv := TowerReduction.smul c h hn (fun i => (a i)⁻¹) y (h.inverse a ha) hy
  let v := fun i => (a i)⁻¹ • y i
  let f := fun i (x : V i) => x - g i x • v i
  have hr := all_rows (p := p) (V := V) (cs := ds) (xs := xs)
    (Nonunit.basis_width (fun i => tower (b i) (c i)) (hn.mul h.size)) hx
  have hs := hg (Δ := Γ.bindFin m) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun z => (xs z.1).get z.2) hr
  have hw := TowerReduction.smul (Γ := Γ.bindFin m) (b := fun z => b z.1)
    (fun z => c z.1) (h.liftFin m) (hn.liftFin m)
    (fun z => g z.1 ((xs z.1).get z.2)) (fun z => v z.1) hs (hv.liftFin m)
  apply (map_rows (l := xs) (cs := ds) f (Elimination.count (cs := ds) (xs := xs) hx)
    (sub_row (Γ := Γ.bindFin m) (ds := fun z => ds z.1) (x := fun z => (xs z.1).get z.2)
      (y := fun z => g z.1 ((xs z.1).get z.2) • v z.1)
      (h.prime.liftFin m) hr hw)).congr
  intro i
  have eq := he i
  unfold BlockRun.pivot at eq
  rw [projectRows,eq]

end LinearTests

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
