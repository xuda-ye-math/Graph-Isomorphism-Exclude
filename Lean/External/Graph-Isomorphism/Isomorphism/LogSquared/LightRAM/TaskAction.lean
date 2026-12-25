module

public import Isomorphism.LogSquared.LightRAM.TaskRows
public import Isomorphism.LogSquared.LightRAM.RepairImage

@[expose] public section

/-! # Conjugate a scalar-major matrix unit by the actual projective lift -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
open GI.LogSquared.Wide.Wire.CoordinatePlay
namespace FieldFirst

variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i))
open GI.RAM.Quartic.Elimination


open PointBoard.Correction

theorem transform (h : Nonunit.Visible Γ b) (hn : Num Γ n) (A : ∀ i, End (K i) (V i))
    (hs : NativeEntries b c Γ (fun i j => A i (c i j)))
    (j : ∀ i, Fin (k i * n i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Elimination.row (Coordinates.fromBasis (major (b i) (c i))).tests
      (A i (major (b i) (c i) (j i)))) := by
  apply (scaled c h hn (fun i l => A i (c i l)) hs j hj hn).congr
  intro i
  rw [major,Basis.reindex_apply,Basis.smulTower_apply,map_smul]
  rfl

end FieldFirst

attribute [local instance] Job.baseModule Job.baseTower
open PointBoard.Correction
open GI.RAM.Auxiliary.SingleExponential

namespace ReadyTask
variable {aux : Solver} {t : α → Task} (h : ReadyTask aux Γ t)
include h

theorem actions : Pure.Actions Γ (fun i => (t i).job) := by
  intro β Δ e inc g s hg hs
  let u := t ∘ e
  let : ∀ i, Module (ZMod (u i).x.B.p) (End (u i).x.B.F (u i).x.N.V) :=
    fun i => (u i).endModule
  let : ∀ i, IsScalarTower (ZMod (u i).x.B.p) (u i).x.B.F (End (u i).x.B.F (u i).x.N.V) :=
    fun i => (u i).endTower
  have v : Visible aux Δ (fun i => (u i).x) := (h.pull (Δ := Δ) e inc.port inc.value).visible
  let k : ∀ i, (u i).x.N.A.ambient := fun i => (g i).val
  let A := fun i => (u i).x.N.D.action.act (k i)
  let B := fun i => unitsBasis (u i).x.N.b
  let b := fun i => (u i).x.N.b
  have w := readActions b v.field v.data.n A (v.forward k hg)
  exact FieldFirst.transform B v.field (v.data.n.mul v.data.n)
    (fun i => (A i).conj.toLinearMap) (conjugateRows _ b v.field v.data.n A w.1 w.2) s hs

end ReadyTask

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
