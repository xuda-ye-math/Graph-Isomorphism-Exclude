module

public import Isomorphism.LogSquared.LightRAM.PostEntries

@[expose] public section

/-! # Close the passage from extension-field comparisons to pure prime-field calls -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

theorem fieldCoordinate {p k m : ℕ} [Fact p.Prime] {K C : Type} [Field K]
    [Algebra (ZMod p) K] [Ring C] [Algebra K C] [Algebra (ZMod p) C]
    [IsScalarTower (ZMod p) K C] (d : Basis (Fin k) (ZMod p) K)
    (a : Basis (Fin m) K C) (j : Fin (k*m)) :
    d j.divNat • a j.modNat = ((d.smulTower a).reindex finProdFinEquiv) j := by
  rw [Basis.reindex_apply,Basis.smulTower_apply]
  rfl

namespace ReadyTask
variable {aux : Solver} {t : α → Task} (h : ReadyTask aux Γ t)
include h

theorem columns : Pure.Coeff Γ (fun i => (t i).job) := by
  intro β Δ e inc j s hj hs
  let u := t ∘ e
  let : ∀ i, Module (ZMod (u i).x.B.p) (End (u i).x.B.F (u i).x.N.V) :=
    fun i => (u i).endModule
  let : ∀ i, IsScalarTower (ZMod (u i).x.B.p) (u i).x.B.F (End (u i).x.B.F (u i).x.N.V) :=
    fun i => (u i).endTower
  have v : Visible aux Δ (fun i => (u i).x) := (h.pull (Δ := Δ) e inc.port inc.value).visible
  let : ∀ i, Algebra (ZMod (u i).x.B.p) (u i).x.N.C := fun i => (u i).baseAlgebra
  let : ∀ i, IsScalarTower (ZMod (u i).x.B.p) (u i).x.B.F (u i).x.N.C :=
    fun i => (u i).algebraTower
  let B := fun i => unitsBasis (u i).x.N.b
  let A := fun i => (u i).x.post (j i)
  apply (FieldFirst.transform B v.field (v.data.n.mul v.data.n)
    A (v.postEntries j hj) s hs).congr
  intro i
  apply congrArg (u i).job.row
  change (u i).x.post (j i) ((u i).job.q.b (s i)) = _
  refine ((u i).x.post_apply (j i) ((u i).job.q.b (s i))).trans ?_
  apply congrArg (fun v : (u i).x.N.C => op v • ((u i).job.q.b (s i)))
  exact fieldCoordinate (u i).x.B.e (u i).x.N.a (j i)

end ReadyTask

theorem convert : Conversion aux := by
  intro α Γ t h
  exact h.fields h.columns h.actions

theorem Prepared.solve {c : α → Comparison} (h : Prepared Γ c aux)
    (hp : Physical aux) : Word Γ (fun i => (c i).wire) :=
  h.answer hp convert

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
