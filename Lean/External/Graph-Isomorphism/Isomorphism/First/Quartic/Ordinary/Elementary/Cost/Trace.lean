module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import GIReduce.Bound.Height.Initial.Scale
public import Isomorphism.First.Quartic.Ordinary.RowInitial.Credit
public import Isomorphism.First.Quartic.Ordinary.Elementary.OrbitController
public import Isomorphism.First.Quartic.Ordinary.Elementary.Linear

@[expose] public section

/-!
# The number of active events at a visited site

The layer program fixes the full trace of child visits and the
ordered list of external requests. A selected equation contributes
a contiguous sublist of each, including repetitions. The two
length bounds below require no estimate on a child's input size.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Regular Regular.ElementaryControl Regular.Comparison
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Regular.ElementaryControl

private theorem part_le {X Y : Type*} (l : List X) (f : X → List Y)
    {x : X} (hx : x ∈ l) : (f x).length ≤ (l.flatMap f).length := by
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => (f a).length) hx)

private theorem visit_le {X : Type*} (l : List X) (f : X → ℕ) (hf : ∀ x, 0 < f x) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have := hf x
    omega

variable {a : Site} {x : Window a} {q : x.Question}

def events (a : Site) := a.P.count a.f a.node + ((a.P.execute a.node).requests a.f).length

theorem site_events (p : a.Job) (hp : p ∈ a.path) :
    (a.visits p).length + (a.external p).length ≤ events a := by
  have hv := part_le a.path a.visits hp
  have he := part_le a.path a.external hp
  rw [a.trace] at hv
  rw [a.requests] at he
  refine Nat.add_le_add (hv.trans ?_) he
  rw [a.P.unfold_count]
  exact (visit_le _ _ (fun i => a.P.count_pos (a.B.next a.node i) a.f)).trans
    (Nat.le_add_left _ _)

theorem Live.event_count (h : Live x q) :
    ((x.fragment q).visits a.f).length + ((x.fragment q).body.requests a.f).length ≤ events a := by
  cases h with
  | direct y hy => exact site_events (.direct (.affine y)) hy
  | copy z y hy => exact site_events (.double z (.affine y)) hy

theorem Live.chosen_count (h : Live x q) {b : Elementary.Branch q.request.task x.F}
    (hb : q.request.branch = b) :
    (x.result q b).children.length + (x.result q b).queries.length ≤ events a := by
  subst b
  exact h.event_count

def capacity (t : Raised.Plan) (N : ℕ) :=
  N^(GI.Bound.HeightScale.visitExponent) + N^(GI.Bound.HeightScale.visitExponent) * Initial.power t.rules.prices.calls N

theorem capacity_poly (t : Raised.Plan) : Poly (capacity t) :=
  (power_poly _).add ((power_poly _).mul (Initial.power_poly' _))

end Regular.ElementaryControl

namespace Invocation

variable {d e k N m : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e) (hN : a.credit ≤ N)
    (hy : a.visited y)

include hN hy

theorem activeEvents : events (a.site y) ≤ capacity t N := by
  have hc := (a.count (.inl y) hy).trans (Nat.pow_le_pow_left (a.measure_bound hN) _)
  have hr := a.P.requests (.inl y) a.f (program_priced U.S U.h (GI.Faithful.Ordinary.Frame.Enumeration.Core.top U.S) a.L)
  exact Nat.add_le_add hc (hr.trans (Nat.mul_le_mul hc
    (Initial.power_le t.rules.prices.calls a.j (a.param_bound hN) (a.measure_bound hN))))

end Invocation

end GI.Quartic.OrdinaryRAM
