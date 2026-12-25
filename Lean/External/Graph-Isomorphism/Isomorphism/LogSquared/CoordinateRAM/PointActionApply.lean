module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionEntries
public import GIMachine.Quartic.Affine.Factor.Operations

@[expose] public section

/-! # Evaluate rectangular maps between two displayed extension bases -/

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

open GI.FiniteAlgebra.ExtensionRows
variable {n m : α → ℕ} {V U : α → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module (K i) (U i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    [∀ i, Module (ZMod (p i)) (U i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (U i)]
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i)) (d : ∀ i, Basis (Fin (m i)) (K i) (U i))
    (T : ∀ i, V i →ₗ[K i] U i)

theorem applyMap (h : Nonunit.Visible Γ b) (hn : Num Γ n) (hm : Num Γ m)
    (a : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ r : ∀ i, Fin (m (e i)), Num Δ (fun i => (r i).val) →
      ∀ s : ∀ i, Fin (n (e i)), Num Δ (fun i => (s i).val) →
      Word Δ (fun i => row (Coordinates.fromBasis (b (e i))).tests
        ((d (e i)).repr (T (e i) (c (e i) (s i))) (r i))))
    (v : ∀ i, V i) (hv : Word Γ (fun i => row (Coordinates.fromBasis
      (tower (b i) (c i))).tests (v i))) :
    Word Γ (fun i => row (Coordinates.fromBasis (tower (b i) (d i))).tests (T i (v i))) := by
  apply TowerReduction.assemble d h.size hm
  intro β Δ e inc r hr
  let t := fun i => n (e i)
  let y := fun i (s : Fin (t i)) => (c (e i)).repr (v (e i)) s *
    (d (e i)).repr (T (e i) (c (e i) s)) (r i)
  have j : Inclusion Γ (Δ.bindFin t) (fun z => e z.1) :=
    ⟨some ∘ inc.port,fun i z => inc.value i z.1⟩
  have hw := TowerReduction.extract (Γ := Δ.bindFin t) (b := fun z => b (e z.1))
    (fun z => c (e z.1)) ((h.size.weaken inc).liftFin t) (fun z => v (e z.1))
    ((hv.weaken inc).liftFin t) Sigma.snd (Num.finIndex Δ t)
  have ha := a j (fun z => r z.1) (hr.liftFin t) Sigma.snd (Num.finIndex Δ t)
  have prod := ((h.weaken inc).liftFin t).mul
    (fun z => (c (e z.1)).repr (v (e z.1)) z.2)
    (fun z => (d (e z.1)).repr (T (e z.1) (c (e z.1) z.2)) (r z.1)) hw ha
  apply (Factor.field_sum (h.weaken inc) (hn.weaken inc) y prod).congr
  intro i
  apply congrArg (row (Coordinates.fromBasis (b (e i))).tests)
  change _ = (d (e i)).coord (r i) (T (e i) (v (e i)))
  rw [← (c (e i)).sum_repr (v (e i)),map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,Basis.coord_apply,y]

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
