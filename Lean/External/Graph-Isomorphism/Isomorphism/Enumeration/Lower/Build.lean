module

public import Isomorphism.Enumeration.Lower.Operations
public import Isomorphism.First.Quartic.Tables.Projection
public import Isomorphism.First.Caller.Listed.Trials
public import GIMachine.First.Quartic.Impose.Regroup
public import Isomorphism.Enumeration.Lower.Encoding
public import Isomorphism.First.Quartic.Tables.Price
public import Isomorphism.First.Quartic.Impose.Raw
public import Isomorphism.Enumeration.Lower.Execution

@[expose] public section

/-!
# Wires and exact logs of the cell loop

Removing the auxiliary presentation does not change the projected
subgroup or the order of the three constraints in any cell. Each
cell on the ambient table gives precisely the subgroup reply and log
when the request bounds are enlarged again.
-/

namespace GI.Enumeration.Table.Lower.ImposeBlock

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Quartic.Impose GI.Tables
open GI.Quartic.Table.Intersections

variable {r : Rates} (j : Case r) {m : ℕ}
    (cs : Fin m → Fin m → List (Answer j.x.acting))

def project (z : Answer j.x.acting) : Cell j.w.p :=
  z.map (GeneratorCoset.project j.x.scope.base.action)

def request : Request :=
  ⟨j.w.p,m,project j (Orbit.start j.scope.base),fun a b => (cs a b).map (project j)⟩

def sheet (grid : j.Grid m) : Sheet :=
  ⟨j.w.p,m,fun a b => project j (grid a b)⟩

theorem request_input : (request j cs).input = input j cs := rfl

theorem sheet_output (grid : j.Grid m) : (sheet j grid).output = output j grid := rfl

def select (i : Fin m × Fin m) := j.scope.operands (cs i.1 i.2)

abbrev ambientCall (i : Fin m × Fin m) :=
  ListedBlock.call j.hd j.w j.h j.hf j.Inner (select j cs i)

theorem packed_eq (l : List (Answer j.x.acting)) :
    packed (project j (Orbit.start j.scope.base)) (l.map (project j)) =
      Driver.frame (First.Listed.bundle j.R (j.scope.operands l)) := by
  rw [packed,frames,← List.map_reverse,List.flatMap_map,GI.Quartic.Table.Intersections.bundle]
  rfl

theorem request_output :
    (request j cs).output = Codec.nat.put j.w.p ++ (Codec.nat.put m ++
      First.Listed.trials j.R (select j cs) (Layer.pairs m)) := by
  simp only [Request.output,Request.trials,request,packed_eq,First.Listed.trials,
    Layer.pairs,List.product,List.flatMap_assoc,List.flatMap_map]
  rfl

theorem output_at (a b : Fin m) :
    j.answer ((call j cs).run j.g a b) =
      Orbits.wire j.w j.h j.hf ((ambientCall j cs (a,b)).run (GI.Quartic.Table.Intersections.replies j.g)) := by
  rw [call,Fixed.matrix_apply]
  exact (projection j.scope (cs a b) j.g j.hd j.valid).1.symm

theorem sheet_flat :
    (sheet j ((call j cs).run j.g)).flat =
      (Layer.pairs m).flatMap fun i =>
        Orbits.wire j.w j.h j.hf ((ambientCall j cs i).run (GI.Quartic.Table.Intersections.replies j.g)) := by
  change ((List.finRange m).flatMap fun a => (List.finRange m).flatMap fun b =>
    j.answer ((call j cs).run j.g a b)) = _
  rw [Layer.pairs,List.product,List.flatMap_assoc]
  simp only [List.flatMap_map,output_at]

theorem sheet_input :
    (sheet j ((call j cs).run j.g)).input =
      Codec.nat.put j.w.p ++ (Codec.nat.put m ++ ((Layer.pairs m).flatMap fun i =>
        Orbits.wire j.w j.h j.hf ((ambientCall j cs i).run (GI.Quartic.Table.Intersections.replies j.g)))) := by
  rw [Sheet.input,sheet_flat]
  rfl

theorem log_eq :
    ((Layer.pairs m).flatMap fun i => (ambientCall j cs i).requests (GI.Quartic.Table.Intersections.replies j.g)).map
      includeTask = (call j cs).requests j.g := by
  rw [call,Fixed.matrix,Query.requests_bind,Query.requests,List.append_nil,
    Collect.requests,List.map_flatMap]
  exact congrArg (fun f => (Layer.pairs m).flatMap f) (funext fun i =>
    (projection j.scope (cs i.1 i.2) j.g j.hd j.valid).2)

end GI.Enumeration.Table.Lower.ImposeBlock

/-!
# Bounds for the descriptors and all visits

One common allowance dominates the number of cells, all unpadded
raw costs and both input sizes of the framing programs. Its polynomial
depends only on the fixed operation rate.
-/

namespace GI.Enumeration.Table.Lower.ImposeBlock

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.Tables
open GI.Quartic.Table.Intersections

def quota (r : Rates) (N : ℕ) := allowance r.operation ((Upper.cap N)^2)

theorem quota_poly (r : Rates) : Poly (quota r) :=
  (allowance_poly _).comp (First.Stage.power Upper.cap_poly 2)

theorem room (r : Rates) (N : ℕ) : Upper.cap N ^ 2 ≤ quota r N :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem beyond (r : Rates) (N : ℕ) : Upper.cap N ≤ quota r N :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (room r N)

def initialSize (q : ℕ) := q + (q^7 + (q + ((q + ((4+q^7*3)*q))*q)))

def finalSize (q : ℕ) := q + (q + q^8)

theorem initial_poly : Poly initialSize := by
  have h := First.Stage.power Poly.input 7
  have cell := (Poly.const 4).add (h.mul (Poly.const 3))
  have row := Poly.input.add (cell.mul Poly.input)
  exact Poly.input.add (h.add (Poly.input.add (row.mul Poly.input)))

theorem final_poly : Poly finalSize :=
  Poly.input.add (Poly.input.add (First.Stage.power Poly.input 8))

private theorem flat_bound {I : Type} (f : I → Bits) (l : List I)
    (n : ℕ) (h : ∀ i ∈ l, (f i).length ≤ n) : (l.flatMap f).length ≤ n*l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,
      Nat.add_comm (n*l.length)]
    exact Nat.add_le_add h.1 (ih h.2)

variable {r : Rates} (j : Case r) {m : ℕ}
    (cs : Fin m → Fin m → List (Answer j.x.acting))

theorem base_bits : (Orbits.bits j.w j.h j.hf).length + 2 ≤ quota r j.N :=
  (Nat.le_add_right _ _).trans ((Upper.bits j).trans (beyond _ _))

theorem common (hm : m ≤ j.size ^ 4) : m+1 ≤ quota r j.N :=
  (Upper.rows j hm).trans (beyond _ _)

theorem visits (hm : m ≤ j.size ^ 4) : (Layer.pairs m).length ≤ quota r j.N := by
  rw [Layer.pairs_length]
  exact (Nat.pow_le_pow_left ((Nat.le_succ _).trans (Upper.rows j hm)) _).trans (room _ _)

theorem operands (hl : ∀ a b, (cs a b).length = 3) (i : Fin m × Fin m) :
    (select j cs i).length ≤ Upper.cap j.N ^ 2 := by
  have h := (j.t.min_measure j.R).trans (Upper.original j)
  rw [select,Fixed.Scope.operands,List.length_map,List.length_cons,hl]
  exact le_trans (by decide : 3+1 ≤ 2^2) (Nat.pow_le_pow_left (by omega) _)

theorem charged (hl : ∀ a b, (cs a b).length = 3)
    (hc : ∀ a b, ∀ z ∈ cs a b, Compact j.w.p z) (i : Fin m × Fin m) :
    Orbits.cost j.w j.h j.hf (GI.Quartic.Table.Intersections.replies j.g) (ambientCall j cs i) ≤ quota r j.N := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) (Upper.cap j.N)
  exact price (GI.Quartic.Table.Intersections.replies j.g) _ _ (j.scope.operands_compact _ (hc i.1 i.2))
    ((Upper.bits j).trans h) ((Upper.original j).trans h) (operands j cs hl i)

theorem answer_bound (z : Answer j.x.acting) (hz : Compact j.w.p z) :
    (j.answer z).length ≤ (quota r j.N)^7 := by
  have h := Orbits.wire_size (base_bits j) (j.scope.send z) (j.scope.send_compact hz)
  change (First.Listed.wire j.R (j.scope.send z)).length ≤ _ at h
  rw [wire_send] at h
  exact h

theorem entry_bound (l : List (Answer j.x.acting)) (hl : l.length = 3)
    (hc : ∀ z ∈ l, Compact j.w.p z) :
    (entry j l).length ≤ 4 + (quota r j.N)^7 * 3 := by
  have h := flat_bound j.answer l _ (fun z hz => answer_bound j z (hc z hz))
  rw [hl] at h
  unfold entry Codec.list
  rw [List.length_append,Codec.nat_length,List.length_map,List.flatMap_map,hl]
  exact Nat.add_le_add le_rfl h

theorem input_bound (hm : m ≤ j.size ^ 4) (hl : ∀ a b, (cs a b).length = 3)
    (hc : ∀ a b, ∀ z ∈ cs a b, Compact j.w.p z) :
    (input j cs).length ≤ initialSize (quota r j.N) := by
  let q := quota r j.N
  let f := fun a b => entry j (cs a b)
  have h := common j hm
  have h' : m ≤ q := (Nat.le_succ _).trans h
  have line (a : Fin m) : (First.Stage.rowBits f a).length ≤ q + (4+q^7*3)*q := by
    have e := flat_bound (f a) (List.finRange m) _ (fun b _ =>
      entry_bound j (cs a b) (hl a b) (hc a b))
    rw [List.length_finRange] at e
    rw [First.Stage.rowBits,List.length_append,Codec.nat_length]
    exact Nat.add_le_add h (e.trans (Nat.mul_le_mul_left _ h'))
  have grid := flat_bound (First.Stage.rowBits f) (List.finRange m) _ (fun a _ => line a)
  rw [List.length_finRange] at grid
  have seed := answer_bound j (Orbit.start j.scope.base)
    (shrink_compact j.scope.base (some (Tables.Input.whole j.scope.base)))
  simp only [input,List.length_append,Codec.nat_length]
  exact Nat.add_le_add ((Upper.degree j).trans (beyond r _))
    (Nat.add_le_add seed (Nat.add_le_add h (grid.trans (Nat.mul_le_mul_left _ h'))))

theorem sheet_bound (hm : m ≤ j.size ^ 4) (grid : j.Grid m)
    (h : (sheet j grid).flat.length ≤ (quota r j.N)^8) :
    (sheet j grid).input.length ≤ finalSize (quota r j.N) := by
  simp only [First.Quartic.Impose.Sheet.input,List.length_append,Codec.nat_length]
  exact Nat.add_le_add ((Upper.degree j).trans (beyond r _)) (Nat.add_le_add (common j hm) h)

end GI.Enumeration.Table.Lower.ImposeBlock

/-!
# Recovering the calls of the enlarged presentation

Run the original table program on all cell conjunctions and transport
its entire trace to the padded table. The same block and fee function
work for every admissible degree.
-/

noncomputable section

namespace GI.Enumeration.Table.Lower.ImposeBlock

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Quartic.Impose GI.RAM.Formula GI.Tables
open GI.Quartic.Table.Intersections

variable {deg k : ℕ} {r : Rates} (hk : deg+25 ≤ k)

def loopCode (r : Rates) (hk : deg+25 ≤ k) : Block :=
  ListedBlock.core First.Seed.solver (Orbits.Meet.build (deg+20) k r hk)

def loopCost (r : Rates) (hk : deg+25 ≤ k) (N : ℕ) :=
  ListedBlock.coreFee First.Seed.solver (Orbits.Meet.build (deg+20) k r hk) (quota r N)

theorem loop_poly (r : Rates) : Poly (loopCost r hk) :=
  (Poly.const _).mul (First.Stage.power (quota_poly r) _)

variable (j : Case r) {m : ℕ} (cs : Fin m → Fin m → List (Answer j.x.acting))
    (hn : m ≤ j.size ^ 4) (hl : ∀ a b, (cs a b).length = 3)
    (hc : ∀ a b, ∀ z ∈ cs a b, Compact j.w.p z)

include hn hl hc in
theorem engine (s : State) (hs : (localPort (deg + 15)).prepared j.d s)
    (ht : s.reg (30+deg) = Orbits.bits j.w j.h j.hf) :
    let D := call j cs
    let x := sheet j (D.run j.g)
    LocalRun (j.port k) (loopCode r hk) (s.set 0 (request j cs).output)
      (s.set 0 x.input) (D.requests j.g) (loopCost r hk j.N) ∧
      x.input.length ≤ finalSize (quota r j.N) := by
  let u := s.set 0 []
  have hu : (localPort (deg+15)).prepared j.d u := by
    refine ⟨fun i hi => ?_,?_⟩
    · rw [show u = _ from rfl,State.set_other _ (show i ≠ 0 by omega)]
      exact hs.1 i hi
    change u.reg 26 = _
    rw [show u = _ from rfl,State.set_other _ (by decide)]
    exact hs.2
  have hb : u.reg (30+deg) = Orbits.bits j.w j.h j.hf :=
    (State.set_other _ (by omega) _).trans ht
  have hr : m ≤ (Layer.pairs m).length := by
    rw [Layer.pairs_length]
    exact Nat.le_self_pow (by decide) _
  let B := Orbits.Meet.build (deg+20) k j.Inner hk
  have h := GI.Quartic.Table.Lower.ImposeBlock.raw First.Seed.solver B hu (State.set_here ..) j.hd
    (GI.Quartic.Table.Intersections.replies j.g) (good j.g j.valid) (select j cs) (Layer.pairs m) hr hb
    (fun i _ => j.scope.operands_compact _ (hc i.1 i.2)) (base_bits j) (visits j hn)
    (fun i _ => (operands j cs hl i).trans (room r _)) (fun i _ => charged j cs hl hc i)
  have run := relay j.g _ _ _ _ _ h.1
  rw [← request_output j cs,← sheet_input j cs,log_eq j cs,show u = _ from rfl,State.set_set,State.set_set] at run
  refine ⟨run,sheet_bound j hn _ ?_⟩
  rw [sheet_flat]
  exact h.2

end GI.Enumeration.Table.Lower.ImposeBlock

end

/-!
# A concrete implementation of the lower conjunction grid

The first program compiles the lists of projected conditions into a
nested stack. The loop invokes only the ordinary pair service. The
last program restores the row counts of the resulting grid.
-/

noncomputable section

namespace GI.Enumeration.Table.Lower.ImposeBlock

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Quartic.Impose GI.RAM.Formula GI.Tables

variable {deg k : ℕ}

def total (r : Rates) (hk : deg+25 ≤ k) (A a B b N : ℕ) :=
  1 + A*(initialSize (quota r N)+1)^a +
    (1 + loopCost r hk N + B*(finalSize (quota r N)+1)^b)

theorem total_poly (r : Rates) (hk : deg+25 ≤ k) (A a B b : ℕ) :
    Poly (total r hk A a B b) := by
  have hp := (initial_poly.comp (quota_poly r)).add (Poly.const 1)
  have hq := (final_poly.comp (quota_poly r)).add (Poly.const 1)
  have start := (Poly.const 1).add ((Poly.const A).mul (First.Stage.power hp a))
  have loop := (Poly.const 1).add (loop_poly hk r)
  exact start.add (loop.add ((Poly.const B).mul (First.Stage.power hq b)))

theorem available (deg k : ℕ) (r : Rates) (hk : deg+25 ≤ k) :
    Nonempty (ImposeBlock deg k r) := by
  obtain ⟨P,A,a,start⟩ := Request.transform.program
  obtain ⟨Q,B,b,finish⟩ := Sheet.transform.program
  obtain ⟨C,c,price⟩ := total_poly r hk A a B b
  let code := Block.seq (.basic (P (deg+15))) (.seq (loopCode r hk) (.basic (Q (deg+15))))
  refine ⟨code,C*2^c,c,?_⟩
  intro j m cs _ hn hl hc D s hs ht _
  have hh : First.high (deg+15) s := fun i hi => hs.1 i (.inr hi)
  have pre := start _ (request j cs) s hh
  have post := finish _ (sheet j (D.run j.g)) s hh
  have main := engine hk j cs hn hl hc s hs ht
  have run := LocalRun.after pre (main.1.before post)
  rw [request_input,sheet_output] at run
  refine run.mono (le_trans ?_ ((price j.N).trans ?_))
  · unfold total
    exact Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left A
        (Nat.pow_le_pow_left (Nat.add_le_add_right (input_bound j cs hn hl hc) _) _)) 1)
      (Nat.add_le_add_left (Nat.mul_le_mul_left B
        (Nat.pow_le_pow_left (Nat.add_le_add_right main.2 _) _)) _)
  · rw [Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := j.nonzero; omega) _)

def build (deg k : ℕ) (r : Rates) (hk : deg+25 ≤ k) : ImposeBlock deg k r :=
  Classical.choice (available deg k r hk)

end GI.Enumeration.Table.Lower.ImposeBlock

end

/-!
# A degree-independent lower stage

The first segment performs the entire sweep. The continuation is
invoked on the table of merged answers with the same multiplier as
for the child jobs. The positive setup charge pays for all local work
without increasing this multiplier across the recursive calls.
-/

noncomputable section

namespace GI.Enumeration.Table.Lower

open GI.RAM GI.RAM.First.Affine GI.RAM.First.Listed GI.Tables

namespace Round

variable {r : Rates} (H : Header r) {deg k : ℕ} (I : ImposeBlock deg k r)
    (a : Round r) {C : Control.Code} {F : ℕ}

theorem full_price (cost : price H I a.j.M ≤ F) :
    price H I a.j.M + F * a.sweep.localCost a.j.g +
      F * (a.last.localCost a.j.g + 1) ≤ F * (a.full.localCost a.j.g + 1) := by
  have h := cost.trans (Nat.le_mul_of_pos_right F a.setup_pos)
  rw [full_cost, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  omega

theorem run (h₀ : C.low = low H deg) (h₁ : C.next = next H I)
    (cost : price H I a.j.M ≤ F)
    (tail : a.j.Executes deg k H C F a.U a.xs a.D)
    (s : State) (hs : a.j.Ready deg s) :
    Control.Moves deg C (a.j.port k) (s.set 0 (Control.lower (a.input H)))
      (s.set 0 (Control.back (a.j.answer (a.full.run a.j.g))))
      (a.full.requests a.j.g) (F * (a.full.localCost a.j.g + 1)) := by
  have rest : Control.Moves deg C (a.j.port k) (s.set 0 (a.continueAt H))
      (s.set 0 (Control.back (a.j.answer (a.last.run a.j.g))))
      (a.last.requests a.j.g) (F * (a.last.localCost a.j.g + 1)) :=
    fun cont => tail a.z.p.action a.z.p.kernel a.parents (a.z.p.count_pos a.pos)
      (a.z.p.count_le.trans a.rows) a.parent_small s hs cont
  rw [full_run, full_requests]
  intro _ _ _ cont
  exact Segment.mono (Segment.append (a.scheduled H I hs h₀ h₁ tail) rest)
    (a.full_price H I cost) cont

end Round

namespace Stage

variable {r : Rates} {deg k : ℕ}

theorem construct (H : Header r) (I : ImposeBlock deg k r) :
    ∃ P : Stage deg k H, P.low = Round.low H deg ∧ P.next = Round.next H I := by
  obtain ⟨A,b,bound⟩ := Round.price_bound H I
  refine ⟨⟨Round.low H deg, Round.next H I, A, b, ?_⟩, rfl, rfl⟩
  intro C h₀ h₁ j B U chief solvable small xs D F cost fits short tail
    n ρ ker c pos rows compact s hs _ _ _ cont
  let a : Round r :=
    ⟨j, B, U, chief, solvable, small, xs, fits, n, ρ, ker, c, pos, rows, compact, D, short⟩
  exact a.run H I h₀ h₁ ((bound _ j.M_pos).trans cost) tail s hs cont

def build (deg k : ℕ) (H : Header r) (hk : deg + 25 ≤ k) : Stage deg k H :=
  (construct H (ImposeBlock.build deg k r hk)).choose

theorem build_code (H : Header r) (hk : deg + 25 ≤ k) :
    (build deg k H hk).low = Round.low H deg ∧
    (build deg k H hk).next = Round.next H (ImposeBlock.build deg k r hk) :=
  (construct H (ImposeBlock.build deg k r hk)).choose_spec

end Stage

end GI.Enumeration.Table.Lower

end
