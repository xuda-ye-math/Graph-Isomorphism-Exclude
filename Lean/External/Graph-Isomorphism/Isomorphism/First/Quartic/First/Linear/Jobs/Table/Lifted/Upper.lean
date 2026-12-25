module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Restriction

@[expose] public section

/-!
# Executing the boundary above the solvable subgroup

Each orbit is passed to the mixed restriction interpreter after the
ordered restriction of its grid. The last conjunction retains all
requests, including the ones from repeated orbits.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open Labelled.Subsets (Place Permit RunsAt)
open GI.Vector.Homogeneous.Terminal


variable {α : Type} {Γ : Context α}

namespace FixedRow

variable {b : α → Point} (h : FixedRow Γ b)

include h

theorem access : Labelled.Interpreter.Access Γ (fun i => (b i).problem) := by
  refine ⟨⟨h.degree,h.home.size,h.length_marks,h.unit.m.add h.unit.m,h.n,h.start,
    Num.const _ 3,h.width,h.bound,h.parent,h.mask,h.points,h.toSeen.columns,?_⟩,h.home.ambient⟩
  intro β Δ e inc a c ha hc
  exact (h.toSeen.weaken inc).cell a c ha hc

theorem run (live : Permit Γ (fun i => (b i).z.place) (fun i => (b i).command)) :
    RunsAt Γ (fun i => (b i).z.place) (fun i => (b i).command) := by
  have port : Labelled.Live Γ (fun i => (b i).problem) := by
    refine live.restrict (fun i => (b i).problem.active) (fun i q hq => ?_)
    change q ∈ (b i).z.place.log (b i).command
    rw [(b i).requests]
    exact hq
  have prog := Labelled.Clusters.solver _ h.access port
  exact prog.congr (fun i => congrArg (List.flatMap (b i).z.x.script) (b i).requests.symm)
    (fun i => (b i).response.symm)

end FixedRow

namespace Seen

variable {b : α → Board} (h : Seen Γ b)
    (hk : ∀ i, (b i).z.kernel ≤ (b i).τ.toPerm.ker)

include h

theorem point (j : ∀ i, Fin (b i).n) (hj : Num Γ (fun i => (j i).val)) :
    FixedRow Γ (fun i => (b i).atPoint (hk i) (j i)) :=
  ⟨h.slice j hj,Num.const Γ 0⟩

theorem upper
    (live : Permit Γ (fun i => (b i).z.place)
      (fun i => (b i).z.upper (b i).τ (hk i) (b i).c)) :
    RunsAt Γ (fun i => (b i).z.place) (fun i => (b i).z.upper (b i).τ (hk i) (b i).c) := by
  refine Primitive.Abelian.together h.home h.n (fun i => (b i).one (hk i)) live ?_
  intro β Δ e inc j hj port
  exact ((h.weaken inc).point (fun i => hk (e i)) j hj).run port

end Seen

end GI.Quartic.TableRAM.Lifted.Cover
