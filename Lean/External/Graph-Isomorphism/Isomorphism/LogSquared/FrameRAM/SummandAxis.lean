module

public import Isomorphism.LogSquared.FrameRAM.SummandAccess

@[expose] public section

/-! # Recover a pure factor from one cursor atom and the common kernel -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
namespace Plan
variable (p : Plan) (k : Fin p.length)

def pureRows : List p.v.G :=
  p.v.D.reduce (p.v.D.normal p.s [p.seed k] ++ p.t)

theorem pure_map : (listGroup (p.pureRows k)).map p.π = hull (p.π (p.seed k)) := by
  refine (add_atom p.v.D p.π p.onto p.s p.full (p.seed k) p.t).trans ?_
  rw [p.ker,Subgroup.map_ker_self,sup_bot_eq]

theorem pure_ker : p.π.ker ≤ listGroup (p.pureRows k) := by
  rw [pureRows,p.v.D.reduce_eq,listGroup_append,p.ker]
  exact le_sup_right

theorem pure_iff (x : p.v.G) :
    x ∈ listGroup (p.pureRows k) ↔ ∀ i, i ≠ p.index k → p.π x i = 1 := by
  have h : listGroup (p.pureRows k) = (hull (p.π (p.seed k))).comap p.π := by
    rw [← p.pure_map k,comap_map_eq_self (p.pure_ker k)]
  rw [h,mem_comap]
  let _ : Finite (∀ i, p.T i) := p.bounded.1
  have a := minimal_of_atom (free p.T) (p.atom k)
  have t := silent (p.live k) a.2
  constructor
  · exact fun hx i ne => t i ne hx
  intro hx
  have hu := Summand.full (p.live k)
  obtain ⟨y,hy,he⟩ := show p.π x (p.index k) ∈ (hull (p.π (p.seed k))).map
      (coord p.T (p.index k)) from hu.symm ▸ mem_top _
  have : y = p.π x := by
    funext i
    by_cases hi : i = p.index k
    · subst i; exact he
    exact (show y i = 1 from t i hi hy).trans (hx i hi).symm
  exact this ▸ hy

abbrev axis (j : p.I) := p.pureRows (p.number.symm j)

theorem axis_iff (j : p.I) (x : p.v.G) :
    x ∈ listGroup (p.axis j) ↔ ∀ i, i ≠ j → p.π x i = 1 := by
  rw [axis,p.pure_iff,show p.index (p.number.symm j) = j from p.number.apply_symm_apply _]

end Plan

end Summand

end Node

end GI.LogSquared.FrameRAM
end
