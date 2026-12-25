module

public import Isomorphism.LogSquared.LightRAM.LinearTest

@[expose] public section

/-! # Apply the first available pivot or preserve the whole list -/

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


variable (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (g : ∀ i, V i →ₗ[K i] K i) (hg : Reads c b g Γ)
    (xs : ∀ i, List (V i))
    (hx : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i) (c i))).tests (xs i)))
include h hn hg hx

theorem project :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i) (c i))).tests
      (projectRows (g i) (xs i))) := by
  let ds := fun i => (Coordinates.fromBasis (tower (b i) (c i))).tests
  have hd := Nonunit.basis_width (fun i => tower (b i) (c i)) (hn.mul h.size)
  let m := fun i => (xs i).length
  have hr := all_rows (cs := ds) (xs := xs) hd hx
  have hs := hg (Δ := Γ.bindFin m) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun z => (xs z.1).get z.2) hr
  have hz := vanishes (Γ := Γ.bindFin m) (fun z => Coordinates.fromBasis (b z.1))
    (fun z => g z.1 ((xs z.1).get z.2)) hs
  apply by_pivot (xs := xs) g (Elimination.count (cs := ds) (xs := xs) hx) hz
  · intro β e he
    apply (hx.reindex e).congr
    intro i
    have q := he i
    unfold BlockRun.pivot at q
    rw [projectRows,q]
    rfl
  · intro β e r hr he
    let y := fun i => (xs (e i)).get (r i)
    let d := fun i => ds (e i)
    have hv := row_at (Γ := Γ.reindex e) (cs := d) (xs := fun i => xs (e i))
      (i := r) (hd.reindex e) (hx.reindex e) hr
    refine clearColumn (fun i => c (e i)) (h.reindex e) (hn.reindex e)
      (fun i => g (e i)) ?_ (fun i => xs (e i)) (hx.reindex e) y hv he
    intro γ Δ a inc
    exact hg (Δ := Δ) (e := e ∘ a) ⟨inc.port,inc.value⟩

end LinearTests

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
