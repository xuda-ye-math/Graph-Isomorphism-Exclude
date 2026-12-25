module

public import Isomorphism.LogSquared.FrameRAM.LocalPartTables

@[expose] public section

/-! # Fixed vectors and the moving space via the dual annihilator -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open Submodule

theorem Read.stationary (d : Read Γ a) :
    Known Γ (a := a) (fun i => DualAxis.stationary (a i).act) := by
  constructor
  intro β Δ e inc x hx
  let n := fun i => (a (e i)).order
  let k : Inclusion Δ (Δ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have p := d.pull inc
  have t := hx.liftFin n
  exact every (fun i => (a (e i)).labels) p.order
    (fun i g => (a (e i)).act g (x i) = x i)
    (p.image k (fun z => (a (e z.1)).labels.rows.get z.2) (numbered _)
      (fun z => x z.1) (fun z => x z.1) t t)

theorem Space.fixed_dual (b : Space) (y : b.Forms) :
    y ∈ (DualAxis.moving b.act).dualAnnihilator ↔
      ∀ g, (b.act g).toLinearMap.dualMap y = y := by
  rw [mem_dualAnnihilator]
  constructor
  · intro h g
    apply LinearMap.ext
    intro x
    have t := h _ (DualAxis.diff_mem b.act g x)
    rw [map_sub,sub_eq_zero] at t
    exact t
  · intro h
    change DualAxis.moving b.act ≤ LinearMap.ker y
    apply (Submodule.span_le).mpr
    rintro _ ⟨g,x,rfl⟩
    change y (b.act g x - x) = 0
    rw [map_sub,sub_eq_zero]
    exact DFunLike.congr_fun (h g) x

theorem Space.moving_iff (b : Space) (x : b.V) :
    x ∈ DualAxis.moving b.act ↔
      ∀ y : b.Forms, (∀ g, (b.act g).toLinearMap.dualMap y = y) → y x = 0 := by
  let _ : Module.Finite b.F b.V := Module.Finite.of_finite
  have eq : (DualAxis.moving b.act).dualAnnihilator.dualCoannihilator = DualAxis.moving b.act :=
    Subspace.dualAnnihilator_dualCoannihilator_eq
  rw [← eq]
  simp only [mem_dualCoannihilator,b.fixed_dual]
end Local

end Node

end GI.LogSquared.FrameRAM
end
