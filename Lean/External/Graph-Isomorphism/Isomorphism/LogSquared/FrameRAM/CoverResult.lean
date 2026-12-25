module

public import Isomorphism.LogSquared.FrameRAM.CoverLists
public import Isomorphism.LogSquared.FrameRAM.CoverInput

@[expose] public section

/-! # Restore the full answer from arbitrary translated subgroup answers -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.Position.Batches.Mixed GI.FiniteAlgebra.Dispatch
namespace CoverLists
variable {v : Node} {K : Subgroup v.H} {n : ℕ} (d : CoverLists v K n)

def coset (t : v.H) : GeneratorCoset v.H := ⟨d.basis,t⟩

abbrev child (t : v.H) := v.current (d.coset t)

variable (r : ∀ t, (d.child t).Answer)

def back (t : v.H) := Result.shift (listGroup d.basis).subtype t (r t)

def combine := GeneratorCoset.merge (d.reps.map (d.back r))

theorem back_eq (t : v.H) (hr : answers (r t) = (d.child t).solutions) :
    answers (d.back r t) = v.solutions ∩ RightSet (listGroup d.basis) t := by
  have e : (d.child t).solutions = {g : listGroup d.basis | g.val*t ∈ v.solutions} :=
    Set.ext (v.current_iff (d.coset t))
  erw [back,Result.shift_exact,hr,e,Result.shifted_hits]

theorem combine_eq (hr : ∀ t, answers (r t) = (d.child t).solutions) :
    answers (d.combine r) = v.solutions := by
  refine Prefix.union_map d.reps (d.back r) v.solutions
    (Stack.closed _ v.B.coeff v.v.q.task.commutes _ _) ?_
  intro g
  constructor
  · rintro ⟨u,_,hu⟩
    rw [d.back_eq r u (hr u)] at hu
    exact hu.1
  intro hg
  obtain ⟨t,ht,hg'⟩ := d.cover g
  exact ⟨t,ht,by rw [d.back_eq r t (hr t)]; exact ⟨hg,hg'⟩⟩

end CoverLists

end Node

end GI.LogSquared.FrameRAM
end
