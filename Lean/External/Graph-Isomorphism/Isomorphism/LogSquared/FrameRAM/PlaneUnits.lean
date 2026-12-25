module

public import Isomorphism.LogSquared.FrameRAM.PlaneHomotheties

@[expose] public section

/-! # Read each scalar generator on the displayed prime basis -/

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
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}

variable (h : Read Γ d)
include h

theorem Read.unitAt (j : ∀ i, Fin (d i).e) (hj : Num Γ (fun i => (j i).val)) :
    BasisRAM.Map Γ (fun i => (d i).c) (fun i => (d i).c)
      (fun i => ((d i).unitAt (j i)).toLinearMap) := by
  have b : Shown Γ (fun i => (d i).b) := ⟨h.base.prime,h.scalars.field.size⟩
  let n := fun i => (d i).n
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  refine ⟨h.base,h.base,h.base.collect _ _ ?_⟩
  exact h.scalars.act inc (fun z => (d z.1).b (j z.1)) (fun z => (d z.1).c z.2)
    ((b.entry j hj).liftFin _) ((h.base.liftFin n).entry Sigma.snd (Num.finIndex _ n))

abbrev scaled {p : ℕ} [Fact p.Prime] (a : Plane p) : Moves p :=
  ⟨a.V,a.n,a.c,a.units⟩

theorem Read.scaled : Moves.Read Γ (fun i => Plane.scaled (d i)) := by
  have hl : ∀ i, (Plane.scaled (d i)).steps.length = (d i).e :=
    fun i => by simp [Plane.scaled,units]
  refine Moves.assemble h.base (h.scalars.field.size.congr (fun i => (hl i).symm)) ?_
  intro β Δ e inc j hj
  let k := fun i => (j i).cast (hl (e i))
  have a := (h.pull inc).unitAt k hj
  refine ⟨a.source,a.target,a.images.congr ?_⟩
  intro i
  have eq : (Plane.scaled (d (e i))).steps.get (j i) = (d (e i)).unitAt (k i) := by
    simp [Plane.scaled,units,List.get_eq_getElem,k]
    rfl
  rw [eq]
end Plane

end Node

end GI.LogSquared.FrameRAM
end
