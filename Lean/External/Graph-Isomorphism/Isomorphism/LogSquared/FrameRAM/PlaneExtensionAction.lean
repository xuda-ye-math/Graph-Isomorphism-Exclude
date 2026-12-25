module

public import Isomorphism.LogSquared.FrameRAM.PlaneExtensionMap
public import Isomorphism.LogSquared.FrameRAM.PlaneOperators

@[expose] public section

/-! # Read extended linear maps through the tower basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Positions GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.ShortRead
namespace Plane
namespace Extension
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {d : Plane p} (e : d.Extension)

variable (T : d.maps)
def expanded : e.space.V →ₗ[ZMod p] e.space.V :=
  (T.baseChange e.E).restrictScalars (ZMod p)

theorem entry (j : Fin d.width) (k : Fin e.m) :
    e.expanded T (e.space.c (finProdFinEquiv (j,k))) =
    e.b k • e.send (T (d.basis j)) := by
  change T.baseChange e.E (ExtensionRows.tower e.b e.axesE (finProdFinEquiv (j,k))) =
    e.b k • ((1 : e.E) ⊗ₜ[d.F] T (d.basis j))
  rw [ExtensionRows.tower_apply,map_smul,axesE,Basis.baseChange_apply,LinearMap.baseChange_tmul]

theorem at_index (v : Fin (d.width * e.m)) :
    e.expanded T (e.space.c v) =
      e.b (finProdFinEquiv.symm v).2 • e.send (T (d.basis (finProdFinEquiv.symm v).1)) := by
  convert e.entry T (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2 using 1
  rw [Prod.mk.eta,Equiv.apply_symm_apply]
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}
variable {e : ∀ i, (d i).Extension}
variable (h : Visible Γ e)
include h

theorem Visible.expanded (f : ∀ i, (d i).maps)
    (hf : BasisRAM.Map Γ (fun i => (d i).c) (fun i => (d i).c)
      (fun i => (d i).includeMap (f i))) :
    BasisRAM.Map Γ (fun i => (e i).space.c) (fun i => (e i).space.c)
      (fun i => (e i).expanded (f i)) := by
  have u := h.space
  refine ⟨u.base,u.base,u.base.collect _ _ ?_⟩
  let n := fun i => (d i).width * (e i).m
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  obtain ⟨hj,hk⟩ := TowerReduction.splitIndex (n := fun z : Σ i, Fin (n i) => (d z.1).width)
    (h.field.size.liftFin n) Sigma.snd (Num.finIndex _ n)
  let ix := fun z : Σ i, Fin (n i) => finProdFinEquiv.symm z.2
  let x := fun z : Σ i, Fin (n i) => (d z.1).basis (ix z).1
  have a := (h.orig.pull inc).basisVector (j := fun z => (ix z).1) hj
  have b := (hf.liftFin n).apply x a
  have w := (h.pull inc).send (fun z => f z.1 (x z)) b
  have t := (h.change.target.liftFin n).entry (fun z => (ix z).2) hk
  have p := u.scalars.act inc (fun z => (e z.1).b (ix z).2)
    (fun z => (e z.1).send (f z.1 (x z))) t w
  exact p.congr fun z => congrArg (e z.1).space.put ((e z.1).at_index (f z.1) z.2).symm

end Extension
end Plane

end Node

end GI.LogSquared.FrameRAM
end
