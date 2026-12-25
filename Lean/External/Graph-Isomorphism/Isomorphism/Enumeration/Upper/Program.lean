module

public import Isomorphism.Enumeration.Lower.Encoding
public import Isomorphism.First.Quartic.Tables.Impose
public import GIMachine.First.Quartic.Tables.Queue

@[expose] public section

/-!
# Exact words at the orbit boundaries

The queue uses a roster built from the faithful table. It has exactly
the same numbering as the one used by the induced-action solver. The
initial stack and all returned answers are already in the numbering
expected by the ordinary intersection loop.
-/

namespace GI.Enumeration.Table.Upper

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Affine.Upper GI.Tables
open GI.Tables.Fixed.Enumeration

variable {r : Rates} (H : Header r) (j : Lower.Case r)
    {n : ℕ} (ρ : j.Action n) (hb : j.Gate j.z.base ρ) (c : j.Grid n)

def batch : First.Quartic.Tables.Batch where
  header := H.word j.hd j.x
  table := packet j.x.scope.base ρ c
  slice := Slice.ofCells j.x.scope.base ρ c
  source _ := rfl
  center _ := rfl

theorem initial :
    (batch H j ρ c).initial = Driver.frame (First.Listed.wire j.scope.base
      (Tables.Orbit.start j.scope.base)) := by
  apply congrArg Driver.frame
  apply seed_eq j.scope.base
  rw [columns,List.map_map]
  rfl

abbrev roster (i : Fin n) := Label.Orbit.roster j.scope ρ i
abbrev cells (i : Fin n) := Label.Orbit.cells j.scope ρ c i

theorem visit (i : Fin n) :
    (batch H j ρ c).visit i =
      H.input j.hd j.x (roster j ρ i).action (cells j ρ c i) := by
  exact congrArg (First.Labels.pair (H.word j.hd j.x)) (Slice.output_eq j.x.scope.base ρ c i)

abbrev call := Label.Orbit.one j.scope (Fixed.Enumeration.baseRates r j.d) j.t (by have := j.hd; omega)
  ρ (Labels.rows j.hd j.z) (Labels.policy j.hd j.z j.proj j.main)
    ((Labels.kernel j.hd j.z j.proj).le.trans hb) c

abbrev collect := Collect.fill none (call j ρ hb c) (List.finRange n)

def values := List.ofFn ((collect j ρ hb c).run j.g)

def output (i : Fin n) := j.answer ((call j ρ hb c i).run j.g)

theorem stack :
    frames (output j ρ hb c) (List.finRange n).reverse ++ (batch H j ρ c).initial =
      frames (First.Listed.wire j.scope.base) (values j ρ hb c).reverse ++
        Driver.frame (First.Listed.wire j.scope.base (Tables.Orbit.start j.scope.base)) := by
  rw [initial,values,List.ofFn_eq_map,← List.map_reverse,frames,frames,List.flatMap_map]
  have ev : (collect j ρ hb c).run j.g = fun i => (call j ρ hb c i).run j.g :=
    funext fun i => Collect.at_index _ _ _ _ (List.mem_finRange i)
  rw [ev]
  rfl

theorem compact : ∀ z ∈ values j ρ hb c, Compact j.w.p z :=
  Label.Orbit.all_compact j.scope (Fixed.Enumeration.baseRates r j.d) j.t
    ((by decide : 1 ≤ 5).trans j.hd) ρ (Labels.rows j.hd j.z) (Labels.policy j.hd j.z j.proj j.main)
    ((Labels.kernel j.hd j.z j.proj).le.trans hb) c j.g

theorem output_length (i : Fin n) : (output j ρ hb c i).length ≤ (cap j.N)^7 := by
  have hc : Compact j.w.p ((call j ρ hb c i).run j.g) :=
    compact j ρ hb c _ (List.mem_ofFn.mpr ⟨i,Collect.at_index _ _ _ _ (List.mem_finRange i)⟩)
  exact Primitive.display_length j.scope.base _ hc (degree j)
    ((by decide : 2 ≤ 16).trans ((j.t.min_measure j.R).trans (original j)))

end GI.Enumeration.Table.Upper

/-!
# Executing all transitive subproblems

Each restricted orbit inherits the kernel condition and compact input
cells. The loop body preserves both stacks and returns a single compact
wire. The last state has an empty pending stack and one answer per
visited row in reverse order.
-/

namespace GI.Enumeration.Table.Upper

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Affine.Upper GI.Tables

variable {r : Rates} {H : Header r} {deg k n : ℕ} (B : SingleBlock deg k H)
    (j : Lower.Case r) (ρ : j.Action n) (hb : j.Gate j.z.base ρ) (c : j.Grid n)
    (hm : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c)
    (s : State) (hs : j.Ready deg s)

abbrev log (i : Fin n) := (call j ρ hb c i).requests j.g

include hs in
private theorem ready (xs ys : Bits) :
    let u := queued (deg+14) s xs ys
    (localPort (deg+18)).prepared j.d u ∧ u.reg (30+deg) = Orbits.bits j.w j.h j.hf ∧
      u.reg (42+deg) = (adjustInput j.x).reverse := by
  let u := queued (deg+14) s xs ys
  have hr : (localPort (deg+18)).prepared j.d u := by
    refine ⟨fun a ha => ?_,?_⟩
    · rw [show u = _ from rfl,queued_reg _ _ (by omega) (by omega)]
      exact hs.1.1 a (by omega)
    · change u.reg 26 = _
      rw [show u = _ from rfl,queued_reg _ _ (by omega) (by omega)]
      exact hs.1.2
  have ht : u.reg (30+deg) = Orbits.bits j.w j.h j.hf :=
    (queued_reg _ _ (by omega) (by omega) _ _).trans hs.2.1
  have hw : u.reg (42+deg) = (adjustInput j.x).reverse :=
    (queued_reg _ _ (by omega) (by omega) _ _).trans hs.2.2
  exact ⟨hr,ht,hw⟩

set_option maxHeartbeats 450000 in
include hm hc hs in
theorem each (i : Fin n) (xs ys : Bits) :
    let u := queued (deg+14) s xs ys
    LocalRun (j.port k) B.code (u.set 0 ((batch H j ρ c).visit i))
      (u.set 0 (output j ρ hb c i)) (log j ρ hb c i) (B.A * j.N ^ B.b) := by
  let u := queued (deg+14) s xs ys
  obtain ⟨hr,ht,hw⟩ := ready j s hs xs ys
  have h₀ : 1 ≤ (roster j ρ i).points.length := (Label.Orbit.first j.scope ρ i).isLt
  have hn : (roster j ρ i).points.length ≤ n :=
    (Roster.orbit_size ρ j.scope.base.gens j.scope.base.generated i).trans (Fintype.card_fin n).le
  have hv : j.Gate j.z.base (roster j ρ i).action :=
    hb.trans (Label.Orbit.kernel_roster ρ (roster j ρ i))
  have htr := Roster.transitive ρ j.scope.base.gens j.scope.base.generated i ⟨0,h₀⟩
  rw [visit]
  exact B.run j.main j.d j.hd j.w j.h j.hf j.g j.valid j.x j.hx (roster j ρ i).action hv
    (cells j ρ c i) h₀ htr (hn.trans hm)
    (fun a b => hc ((roster j ρ i).atRow a) ((roster j ρ i).atRow b)) u hr ht hw

end GI.Enumeration.Table.Upper

/-!
# Traversing the ordered queue

An orbit solver is invoked once per row. In particular, several visits
to the same orbit produce the same repetitions in the physical trace
as in the mathematical computation.
-/

noncomputable section

namespace GI.Enumeration.Table.Upper

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Affine.Upper GI.RAM.Formula GI.Tables
open GI.RAM.First.Quartic.Tables (loader)

variable {r : Rates} {H : Header r} {deg k n : ℕ} (B : SingleBlock deg k H)
    (j : Lower.Case r) (ρ : j.Action n) (hb : j.Gate j.z.base ρ) (c : j.Grid n)
    (hm : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c)
    (s : State) (hs : j.Ready deg s) (h₀ : s.reg 0 = [])

def item (H : Header r) (N : ℕ) := loader.fee (inputCap H N) + (cap N)^7

def sweepCost (N : ℕ) := sweepFee (B.A * N^B.b) (item H N) (cap N)

theorem sweep_poly : Poly (sweepCost B) := by
  have per : Poly (item H) :=
    (loader.polynomial.comp (input_poly H)).add (First.Stage.power cap_poly 7)
  have body := (Poly.const B.A).mul (First.Stage.power Poly.input B.b)
  exact (((body.add ((Poly.const 33).mul per)).add (Poly.const 30)).mul cap_poly).add (Poly.const 1)

include hs in
private theorem drained (ys : Bits) :
    queued (deg+14) s [] ys = s.set (31+(deg+14)) ys := by
  apply State.set_eq
  rw [State.set_other _ (show 32+(deg+14) ≠ 31+(deg+14) by omega)]
  exact hs.1.1 _ (.inr (by omega))

def answers := frames (First.Listed.wire j.scope.base) (values j ρ hb c).reverse ++
  Driver.frame (First.Listed.wire j.scope.base (Orbit.start j.scope.base))

include hm hc hs h₀ in
theorem sweep :
    let y := batch H j ρ c
    LocalRun (j.port k) (loop (deg+14) B.code)
      (queued (deg+14) s y.pending y.initial)
      (s.set (31+(deg+14)) (answers j ρ hb c))
      ((collect j ρ hb c).requests j.g) (sweepCost B j.N) := by
  have bounds (i : Fin n) :
      ((batch H j ρ c).visit i).length ≤ item H j.N ∧
      (output j ρ hb c i).length ≤ item H j.N :=
    ⟨(loader.visit (batch H j ρ c) (inputCap H j.N) (input H j ρ c hm hc) i).trans (Nat.le_add_right _ _),
      (output_length j ρ hb c i).trans (Nat.le_add_left _ _)⟩
  have run := loop_run (deg+14) B.code (I := Fin n) (P := j.port k)
    (fun i => (batch H j ρ c).visit i) (output j ρ hb c) (log j ρ hb c)
    (item H j.N) (B.A * j.N^B.b) s h₀ (hs.1.1 1 (.inl (by decide)))
    (each B j ρ hb c hm hc s hs) bounds (List.finRange n) (batch H j ρ c).initial
  rw [drained j s hs,stack,List.length_finRange] at run
  have logs : (collect j ρ hb c).requests j.g = (List.finRange n).flatMap (log j ρ hb c) :=
    Collect.requests _ _ _ _
  rw [logs]
  exact run.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((Nat.le_succ n).trans
    (rows j hm))) _)

end GI.Enumeration.Table.Upper

end

/-!
# Completing the upper computation

The ordinary intersection engine takes the stack left by the row
sweep. The two traces concatenate in execution order, exactly as for
the bind in the solver on induced actions.
-/

noncomputable section

namespace GI.Enumeration.Table.Upper

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Affine.Upper GI.RAM.Formula GI.Tables

variable {r : Rates} {H : Header r} {deg k n : ℕ} (B : SingleBlock deg k H)
    (hk : deg+19 ≤ k) (j : Lower.Case r) (ρ : j.Action n)
    (hb : j.Gate j.z.base ρ) (c : j.Grid n)
    (hm : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c)
    (s : State) (hs : j.Ready deg s) (h₀ : s.reg 0 = [])

def impose (a : Fin n → Answer j.x.acting) :=
  j.scope.impose (Fixed.Enumeration.baseRates r j.d) j.t ((by decide : 1 ≤ 5).trans j.hd) (List.ofFn a)

def finish := impose j ((collect j ρ hb c).run j.g)

set_option maxHeartbeats 500000 in
theorem trace :
    (j.High ρ hb c).run j.g = (finish j ρ hb c).run j.g ∧
    (j.High ρ hb c).requests j.g =
      (collect j ρ hb c).requests j.g ++ (finish j ρ hb c).requests j.g := by
  exact ⟨Query.run_bind j.g (collect j ρ hb c) (impose j),
    Query.requests_bind j.g (collect j ρ hb c) (impose j)⟩

set_option maxHeartbeats 500000 in
include hk hm hs h₀ in
theorem finish_run :
    LocalRun (j.port k) (GI.Quartic.Table.Intersections.code deg (deg+14))
      (s.set (31+(deg+14)) (answers j ρ hb c))
      (s.set 0 (j.answer ((finish j ρ hb c).run j.g)))
      ((finish j ρ hb c).requests j.g) (GI.Quartic.Table.Intersections.fee (deg+14) r.operation (cap j.N)) := by
  have hl : (values j ρ hb c).length + 1 ≤ cap j.N := by
    rw [values,List.length_ofFn]
    exact rows j hm
  exact GI.Quartic.Table.Intersections.run (r := Fixed.Enumeration.baseRates r j.d) (b := deg+14) (deg := deg)
    j.g j.hd hk (Nat.lt_add_of_pos_right (by decide)) j.valid s hs.1 h₀ hs.2.1
    j.scope (values j ρ hb c) (compact j ρ hb c) (bits j) (original j) hl

def process := Block.seq (loop (deg+14) B.code) (GI.Quartic.Table.Intersections.code deg (deg+14))

def processCost (N : ℕ) := 1 + sweepCost B N + GI.Quartic.Table.Intersections.fee (deg+14) r.operation (cap N)

theorem process_poly : Poly (processCost B) :=
  ((Poly.const 1).add (sweep_poly B)).add
    ((GI.Quartic.Table.Intersections.fee_poly (deg+14) r.operation).comp cap_poly)

set_option maxHeartbeats 500000 in
include hk hm hc hs h₀ in
theorem process_run :
    let y := batch H j ρ c
    LocalRun (j.port k) (process B) (queued (deg+14) s y.pending y.initial)
      (s.set 0 (j.answer ((j.High ρ hb c).run j.g)))
      ((j.High ρ hb c).requests j.g) (processCost B j.N) := by
  rw [(trace j ρ hb c).1,(trace j ρ hb c).2]
  exact (sweep B j ρ hb c hm hc s hs h₀).seq (finish_run hk j ρ hb c hm s hs h₀)

end GI.Enumeration.Table.Upper

end

/-!
# Upper machine from the transitive machine

The same program parses the common header, visits all row orbits and
imposes their answers for every degree. Its polynomial depends only
on the fixed solver and its header bound.
-/

noncomputable section

namespace GI.Enumeration.Table.Upper

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.Formula GI.Tables
open GI.RAM.First.Quartic.Tables (loader)

variable {r : Rates} {H : Header r} {deg k n : ℕ} (B : SingleBlock deg k H)
    (hk : deg+19 ≤ k) (j : Lower.Case r) (ρ : j.Action n)
    (hb : j.Gate j.z.base ρ) (c : j.Grid n)
    (hm : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c)
    (s : State) (hs : j.Ready deg s)

def code := Block.seq (.basic (loader.program (deg+14))) (process B)

def fee (N : ℕ) := 1 + loader.fee (inputCap H N) + processCost B N

theorem polynomial : Poly (fee B) :=
  ((Poly.const 1).add (loader.polynomial.comp (input_poly H))).add (process_poly B)

theorem bound : ∃ A e : ℕ, ∀ N : ℕ, 0 < N → fee B N ≤ A * N^e := by
  obtain ⟨A,e,h⟩ := polynomial B
  refine ⟨A*2^e,e,fun N hn => ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact (h N).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

include hs in
private theorem cleared : j.Ready deg (s.set 0 []) := by
  refine ⟨⟨fun i hi => ?_,?_⟩,?_,?_⟩
  · rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1.1 i hi
  · change (s.set 0 []).reg 26 = _
    rw [State.set_other _ (by decide)]
    exact hs.1.2
  · rw [State.set_other _ (by omega)]
    exact hs.2.1
  rw [State.set_other _ (by omega)]
  exact hs.2.2

set_option maxHeartbeats 500000 in
include hk hm hc hs in
theorem run :
    LocalRun (j.port k) (code B) (s.set 0 (H.input j.hd j.x ρ c))
      (s.set 0 (j.answer ((j.High ρ hb c).run j.g)))
      ((j.High ρ hb c).requests j.g) (fee B j.N) := by
  have hs' := cleared j s hs
  have init := loader.run (deg+14) (s.set 0 []) (State.set_here ..)
    (hs'.1.1 1 (.inl (by decide))) (fun i hi => hs'.1.1 i (.inr hi))
    (batch H j ρ c) (inputCap H j.N) (input H j ρ c hm hc)
  have result := LocalRun.after init
    (process_run B hk j ρ hb c hm hc (s.set 0 []) hs' (State.set_here ..))
  rw [State.set_set,State.set_set] at result
  exact result

set_option maxHeartbeats 500000 in
def build (hk : deg+19 ≤ k) : UpperBlock deg k H where
  code := code B
  A := (bound B).choose
  b := (bound B).choose_spec.choose
  run := by
    intro main d hd w h hf g hg x hx z n ρ hb c _ hm hc D s hs ht hw
    let j : Lower.Case r := ⟨main,d,hd,w,h,hf,x,hx,g,hg⟩
    exact (run B hk j ρ hb c hm hc s ⟨hs,ht,hw⟩).mono
      ((bound B).choose_spec.choose_spec j.N j.nonzero)

end GI.Enumeration.Table.Upper

end
