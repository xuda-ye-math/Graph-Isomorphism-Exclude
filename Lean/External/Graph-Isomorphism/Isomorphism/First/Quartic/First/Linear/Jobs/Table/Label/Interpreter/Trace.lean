module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.GroupVisit
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.RefineVisit
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Native
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Serialize

@[expose] public section

/-!
# One trace for the full restriction

The numerical bound uses the visible packet size, the actual
serialized plan length and the supplied upper bound B for expansion.
In particular the possibly much larger proof scale is never read.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

open GI.RAM.First.Quartic.Restriction

theorem covers (D : Problem) {M K : Subgroup D.H} {n : ℕ} (A : Scheme D.H M K)
    (native : LabelScheme.Native D.P A) : Covers D n A := by
  induction A with
  | point p =>
    rw [LabelScheme.Native] at native
    obtain ⟨x,fix,detect,h⟩ := native
    subst p
    exact Covers.point D x fix detect
  | group name le low high il ih =>
    rw [LabelScheme.Native] at native
    exact Covers.group D name le low high (il native.1) (ih native.2)
  | refine e child ih =>
    rw [LabelScheme.Native] at native
    exact Covers.refine D e child (ih native)

namespace Root

variable (p : Problem)

abbrev plan := (p.z.build p.S p.x.r p.x.t).plan
abbrev rows := Label.Orbit.rows p.S p.τ p.i
abbrev input := envelope p.base (rows p) (rows p) p.c (header p) (Plan.Initial.output p)

def reserve := 2 + p.x.s + p.n + p.B + p.k * p.B + (Plan.Initial.output p).length

theorem base : 2 ≤ reserve p ∧ p.x.s + 1 ≤ reserve p := by
  unfold reserve
  omega

theorem expansion : (rows p).rows.length * allowance p.m p.u ≤ reserve p := by
  have he : (rows p).rows.length = p.k := List.length_finRange
  rw [he]
  have := Nat.mul_le_mul_left p.k p.area
  unfold reserve
  omega

theorem bound : p.reply.length ≤ reserve p ^ 7 :=
  GI.Graph.FirstPlans.Frame.Layers.Primitive.display_length p.base _
    (p.z.solve_compact p.S p.x.r p.x.t p.hd p.c p.x.f) (base p).2 (base p).1

theorem trace :
    Trace (steps p) (LabelStack.width (reserve p)) (start (input p)) p.reply
      (p.worker.requests p.x.f) (reserve p ^ 41) := by
  have hp : (header p).length ≤ reserve p := by
    rw [header,Codec.nat_length]
    exact (base p).2
  have ha : (Plan.Initial.output p).length ≤ reserve p := Nat.le_add_left _ _
  have hb : allowance p.m p.u ≤ reserve p := p.area.trans (by unfold reserve; omega)
  have hc : p.A.card ≤ reserve p :=
    ((Finset.card_le_univ _).trans (Fintype.card_fin _).le).trans (by unfold reserve; omega)
  have fits := (p.z.build p.S p.x.r p.x.t).fits
  have size := (Nat.mul_le_mul_left (rows p).rows.length fits.bounds.2.2.1).trans (expansion p)
  have cert := covers p (plan p) (Plan.native p) (base p) hp ha (rows p) (rows p) p.c
    size size p.small
  exact cert.raise (total_cost (rows p) (rows p) (base p).1 fits hc hb
    (expansion p) (expansion p))

end Root

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

