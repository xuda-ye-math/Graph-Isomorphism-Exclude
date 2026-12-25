module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Stage

@[expose] public section

/-!
# Sweeping all orbits with the caller's original presentation

Restriction uses the visible numbered columns. The proof that the
invisible subgroup fixes the current orbit is supplied from the initial
action. The final intersections remain on the original faithful set.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

namespace Instance

variable (x : Instance) (j : Fin x.t.rows)

abbrev fixed : x.μ.ker ≤ (x.session.initial j).action.toPerm.ker :=
  Row.orbit_fixed x.R x.t x.hv j

def start (h : x.session.valid (x.calls j)) : Progress x :=
  ⟨x.session.initial j,x.fixed j,h⟩

end Instance

theorem Stages.computes (h : Stages) : Computes := by
  intro α Γ x degree scale input valid port
  let y := fun i => (x i).session
  obtain ⟨base,hn⟩ := read (x := y) input
  have data : Data Γ x := ⟨degree,scale,input⟩
  have top : Ready Γ y (fun i => (x i).plan) := ⟨base,port,valid⟩
  apply combine (x := y) (fun i => (x i).pos) (fun i => (x i).calls) hn top
  intro β Δ e inc j pos live
  have info := data.weaken inc
  let t := fun i => (x (e i)).start (j i) (live.good i)
  have word := initialWord (x := fun i => y (e i)) j info.input pos
  exact h.transitive (fun i => x (e i)) info t word live


end GI.Quartic.TableRAM.Lifted
