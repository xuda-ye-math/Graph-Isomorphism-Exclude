module

public import GIMachine.First.Quartic.LowerOps.Data
public import GIMachine.First.Joint.Lift.Generators
public import GIMachine.First.Affine.Upper.Split
public import Isomorphism.Enumeration.Lower.Series
public import GIReduce.Table.Fixed.Prepare
public import GIMachine.First.Stage.Grid
public import GIMachine.First.Quartic.LowerOps.Grid
public import Isomorphism.First.Caller.Stage.Encoding
public import GIMachine.First.Quartic.Segments.Code

@[expose] public section

/-!
# Reading a chief job from a lower-series call

The original adjusted packet supplies pairs for the image projection.
The current packet supplies pairs for the moving row action. They share
the same ordered faithful generators. Only the two leading endpoint
lists are used to generate the two full preimages.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Enumeration.LowerOps

open GI.Tables GI.Tables.Fixed GI.Enumeration.Table.Lower
open GI.RAM GI.RAM.First GI.RAM.Formula
open GI.RAM.First.Affine (visible)
open GI.RAM.First.Affine.Transversal (Job)
open GI.RAM.First.Quartic.LowerOps (Data)

variable {r : Rates}

abbrev imageProjection (j : Case r) : Projection j.d j.w.p j.image.b j.x.acting j.image.P :=
  j.proj

abbrev job (j : Case r) (B U : Node j.image) (h : ChiefStep B.group U.group)
    (hn : Nat.card U.group ≤ j.t.measure j.R ^ 14)
    {n : ℕ} (ρ : j.Action n) (c : j.Grid n) : Job where
  G := j.w.baseGroup
  H := j.x.acting
  d := j.d
  s := j.w.p
  n := n
  R := j.extended
  S := j.scope
  B := B.group.comap (imageProjection j).project
  U := U.group.comap (imageProjection j).project
  A := (imageProjection j).factor (B.factor U h)
  ρ := ρ
  c := c
  bound := (16 + j.N) ^ 14
  cap := by
    rw [Factor.count, Pull.order (imageProjection j).project (imageProjection j).onto, ← B.width_exact U h.strict.le]
    exact (B.width_le_card U h.strict.le).trans (hn.trans (Nat.pow_le_pow_left j.bound 14))

variable {α : Type} {Γ : Context α}

private theorem power {n : α → ℕ} (h : Num Γ n) (e : ℕ) :
    Num Γ (fun i => n i ^ e) := by
  induction e with
  | zero => exact (Num.const Γ 1).congr (fun _ => (pow_zero _).symm)
  | succ e ih => exact (ih.mul h).congr (fun _ => (pow_succ _ _).symm)

theorem endpoints {n : α → ℕ} (hn : Num Γ n)
    (x y : ∀ i, List (GI.Faithful.Perm (n i)))
    (l : ∀ i, List (List (GI.Faithful.Perm (n i))))
    (hw : Word Γ (fun i => (Codec.permutation (n i)).list.list.put (x i :: y i :: l i))) :
    Image.PermList Γ x ∧ Image.PermList Γ y := by
  let c := fun i => (Codec.permutation (n i)).list
  let w := fun i => (l i).flatMap (c i).put
  have h₁ : Word Γ (fun i => (c i).put (x i) ++ ((c i).put (y i) ++ w i)) :=
    (hw.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have h₂ : Word Γ (fun i => (c i).put (y i) ++ w i) :=
    (Affine.Upper.skip_word hn h₁).congr (fun _ => Affine.Upper.skips _ _ _)
  have h₃ : Word Γ w :=
    (Affine.Upper.skip_word hn h₂).congr (fun _ => Affine.Upper.skips _ _ _)
  exact ⟨(Restrict.before_word h₁ h₂).congr (fun _ => Restrict.before_append _ _),
    (Restrict.before_word h₂ h₃).congr (fun _ => Restrict.before_append _ _)⟩

theorem data (j : α → Case r)
    (B U : ∀ i, Node (j i).image) (h : ∀ i, ChiefStep (B i).group (U i).group)
    (hn : ∀ i, Nat.card (U i).group ≤ (j i).t.measure (j i).R ^ 14)
    {n : α → ℕ} (ρ : ∀ i, (j i).Action (n i)) (c : ∀ i, (j i).Grid (n i))
    (xs : ∀ i, (j i).Path)
    (hN : Num Γ (fun i => (j i).N)) (hb : Num Γ (fun i => (j i).image.b))
    (he : Word Γ (fun i => (j i).endpoints (B i) (visible (U i) :: xs i)))
    (hx : Word Γ (fun i => adjustOutput (j i).x))
    (hw : Word Γ (fun i => (packet (j i).x.scope.base (ρ i) (c i)).encode)) :
    Data Γ (fun i => job (j i) (B i) (U i) (h i) (hn i) (ρ i) (c i)) := by
  let t := fun i => packet (j i).x.scope.base (ρ i) (c i)
  let t₀ := fun i => packet (j i).x.scope.base (j i).x.action (j i).x.restricted
  have hs : Num Γ (fun i => (j i).w.p) := Restrict.degree_num (t := t) hw
  have hr : Num Γ n := Restrict.rows_num (t := t) hw
  have projection := Restrict.columns_word (t := t₀) hx
  have ambient := Restrict.columns_word (t := t) hw
  obtain ⟨low,high⟩ := endpoints hb (fun i => visible (B i)) (fun i => visible (U i)) xs he
  exact ⟨⟨hs, hr, power ((Num.const Γ 16).add hN) 14,
    Joint.Lift.generators_word (fun i => imageProjection (j i)) ρ (fun i => (B i).gens)
      hs hb hr projection ambient low,
    Joint.Lift.generators_word (fun i => imageProjection (j i)) ρ (fun i => (U i).gens)
      hs hb hr projection ambient high,
    ambient⟩, Restrict.matrix_word (t := t) hw⟩

end GI.Graph.FirstPlans.Frame.Layers.Enumeration.LowerOps

/-!
# Conjunction of the three conditions at every lower cell

One copy of the compressed acting subgroup precedes the entire grid.
The grid uses row-major order, including a unary count for each row.
The answer contains exactly the grid of projected compact cosets.
-/

namespace GI.Enumeration.Table.Lower

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Stage GI.RAM.First.Sweep GI.Tables

namespace ImposeBlock

variable {r : Rates} (j : Case r) {m : ℕ}

def entry (l : List (Answer j.x.acting)) :=
  (Faithful.Payload.cosetCodec j.w.p).option.list.put
    (l.map fun z => z.map (GeneratorCoset.project j.x.scope.base.action))

def input (cs : Fin m → Fin m → List (Answer j.x.acting)) :=
  Codec.nat.put j.w.p ++ (j.answer (Orbit.start j.scope.base) ++
    (Codec.nat.put m ++ gridBits (fun a b => entry j (cs a b))))

def output (c : j.Grid m) :=
  gridBits (fun a b => j.answer (c a b))

def call (cs : Fin m → Fin m → List (Answer j.x.acting)) :=
  Fixed.matrix fun i k =>
    j.scope.impose j.Inner j.t ((by decide : 1 ≤ 5).trans j.hd) (cs i k)

end ImposeBlock

structure ImposeBlock (deg k : ℕ) (r : Rates) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ (j : Case r) {m : ℕ} (cs : Fin m → Fin m → List (Answer j.x.acting)),
    1 ≤ m → m ≤ j.size ^ 4 → (∀ i u, (cs i u).length = 3) →
    (∀ i u, ∀ z ∈ cs i u, Compact j.w.p z) →
    let D := ImposeBlock.call j cs
    ∀ s, (localPort (deg + 15)).prepared j.d s →
      s.reg (30 + deg) = Orbits.bits j.w j.h j.hf →
      s.reg (42 + deg) = (adjustInput j.x).reverse →
      LocalRun (j.port k) code (s.set 0 (ImposeBlock.input j cs))
        (s.set 0 (ImposeBlock.output j (D.run j.g))) (D.requests j.g) (A * j.N ^ b)

end GI.Enumeration.Table.Lower

/-!
# Recursive packets and completed trial streams

A returned grid already includes its inner row lengths. The caller adds
the outer dimension exactly once. A completed list of trials is read
in the order of its transversal and merged in the original scope.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Enumeration.LowerOps

open GI.Tables GI.Tables.Fixed GI.Enumeration.Table.Lower
open GI.RAM GI.RAM.Formula
open GI.RAM.First.Quartic.LowerOps (Data)

variable {r : Rates} {α : Type} {Γ : Context α} {m : α → ℕ} (j : α → Case r)

theorem packet_word (σ : ∀ i, (j i).Action (m i)) (c : ∀ i, (j i).Grid (m i))
    (hh : Word Γ (fun i => header (j i).x.scope.base (σ i)))
    (hm : Num Γ m) (hw : Word Γ (fun i => ImposeBlock.output (j i) (c i))) :
    Word Γ (fun i => (packet (j i).x.scope.base (σ i) (c i)).encode) :=
  ((hh.append hm.put).append hw).congr (fun i =>
    Traversal.packet_eq (j i).x.scope.base (σ i) (c i))

section

variable {j} {n : α → ℕ} {B U : ∀ i, Node (j i).image}
    {h : ∀ i, ChiefStep (B i).group (U i).group}
    {hn : ∀ i, Nat.card (U i).group ≤ (j i).t.measure (j i).R ^ 14}
    {ρ : ∀ i, (j i).Action (n i)} {c : ∀ i, (j i).Grid (n i)}
    (d : Data Γ (fun i => job (j i) (B i) (U i) (h i) (hn i) (ρ i) (c i)))

local notation "J" => fun i => job (j i) (B i) (U i) (h i) (hn i) (ρ i) (c i)

include d

theorem parent_packet (w : ∀ i, (j i).Grid (J i).p.count)
    (hw : Word Γ (fun i => ImposeBlock.output (j i) (w i))) :
    Word Γ (fun i => (packet (j i).x.scope.base (J i).p.action (w i)).encode) :=
  packet_word j (fun i => (J i).p.action) w d.parentHeader d.parents hw

theorem conj_packet (w : ∀ i, (j i).Grid (J i).reps.length)
    (hw : Word Γ (fun i => ImposeBlock.output (j i) (w i))) :
    Word Γ (fun i => (packet (j i).x.scope.base (J i).conj (w i)).encode) :=
  packet_word j (fun i => (J i).conj) w d.conjHeader d.count hw

end

abbrev Branch (x : Case r) (m : ℕ) :=
  Fin m → Cmd x.extended x.Inner x.t (Answer x.x.acting)

def stream (x : Case r) {m : ℕ} (call : Branch x m) :=
  (List.finRange m).flatMap fun i => x.answer ((call i).run x.g)

private theorem result (x : Case r) {m : ℕ} (call : Branch x m) :
    (x.scope.gather call).run x.g = shrink x.scope.base
      (GeneratorCoset.merge (List.ofFn fun i => (call i).run x.g)) := by
  rw [Scope.gather, Query.run, Query.run_bind, Query.run]
  have he : (Tables.Collect.fill none call (List.finRange m)).run x.g =
      fun i => (call i).run x.g := by
    funext i
    exact Tables.Collect.at_index none call x.g _ (List.mem_finRange i)
  rw [he]

theorem gather_word (call : ∀ i, Branch (j i) (m i))
    (hp : Num Γ (fun i => (j i).w.p)) (hm : Num Γ m)
    (hw : Word Γ (fun i => stream (j i) (call i))) :
    Word Γ (fun i => (j i).answer (((j i).scope.gather (call i)).run (j i).g)) := by
  let l := fun i => List.ofFn fun k => (call i k).run (j i).g
  let t := fun i => First.Listed.Merge.Job.ofInput (j i).scope.base (l i)
  have hs : Word Γ (fun i => First.Listed.Merge.stream (j i).scope.base (l i)) := by
    apply (hm.put.append hw).congr
    intro i
    rw [First.Listed.Merge.stream_eq]
    unfold l
    rw [List.length_ofFn, List.ofFn_eq_map, List.flatMap_map]
    rfl
  have hin : Word Γ (fun i => (t i).query) := hp.put.append hs
  have out : Word Γ (fun i => (t i).answer) :=
    hin.letWord (First.Listed.Merge.Job.answer_word.pull t (fun _ => none) (fun _ _ => rfl))
  apply out.congr
  intro i
  unfold t
  rw [First.Listed.Merge.Job.answer_eq, result]
  rfl

end GI.Graph.FirstPlans.Frame.Layers.Enumeration.LowerOps

/-!
# The exact jobs of one abelian chief stage

An ordered pair of parents selects one transporter. Each successful
alignment makes one conjugation-table query per transversal element.
Unreachable pairs have no requests. After the batch, the original
continuation is called once more on the parent table.
-/

namespace GI.Enumeration.Table.Lower

open GI.Graph.FirstPlans.Frame.Layers.Enumeration.LowerOps
open GI.RAM GI.RAM.First.Affine GI.Tables GI.Tables.Fixed
open GI.RAM.First.Quartic.LowerOps (conditions)

structure Round (r : Rates) where
  j : Case r
  B : Node j.image
  U : Node j.image
  chief : ChiefStep B.group U.group
  solvable : Group.IsSolvable U.group
  small : Nat.card U.group ≤ j.t.measure j.R ^ 14
  xs : j.Path
  fits : j.Fits B (visible U :: xs)
  n : ℕ
  ρ : j.Action n
  ker : j.Gate B ρ
  c : j.Grid n
  pos : 1 ≤ n
  rows : n ≤ j.size ^ 4
  compact : SmallCells j.w.p c
  D : j.At U
  short : j.Short D

namespace Round

variable {r : Rates} (a : Round r)

abbrev z := job a.j a.B a.U a.chief a.small a.ρ a.c
abbrev Parent := Fin a.z.p.count
abbrev Index := a.z.L.Index
abbrev Reply := Answer a.j.x.acting
abbrev Q := a.j.Inner.Request a.j.extended a.j.t
abbrev cmd (α : Type) := Cmd a.j.extended a.j.Inner a.j.t α
abbrev input (H : Header r) := a.j.layer H a.B (visible a.U :: a.xs) a.ρ a.c

local instance membership : DecidablePred (· ∈ a.z.B) := a.z.A.membership a.j.scope

local instance abelian : IsMulCommutative (ChiefStep.sectionGroup a.z.B a.z.U) :=
  (Pull.abelian (imageProjection a.j).project (imageProjection a.j).onto).mpr
    (a.B.chief_abelian a.U a.chief a.solvable)

theorem conj_kernel : a.j.Gate a.U a.z.conj := a.z.L.kernel

def trial (b : a.Parent) (u : a.j.x.acting) (i : a.Index) : a.cmd a.Reply :=
  a.z.p.trial a.j.scope a.j.Inner a.j.t ((by decide : 1 ≤ 5).trans a.j.hd)
    a.z.L b a.c u (a.D a.z.conj a.conj_kernel) i

def pair (b : a.Parent) (u : a.j.x.acting) : a.cmd a.Reply :=
  a.j.scope.gather (a.trial b u)

def align (b e : a.Parent) := transporter a.j.scope.base a.z.p.action b e

def cell (b e : a.Parent) : a.cmd a.Reply := a.z.p.align a.j.scope a.pair b e

def sweep : a.cmd (a.j.Grid a.z.p.count) := a.z.p.advance a.j.scope a.pair

def parents := a.sweep.run a.j.g

def last : a.cmd a.Reply := a.D a.z.p.action a.z.p.kernel a.parents

def full : a.cmd a.Reply :=
  a.j.descend (.one a.chief) a.solvable a.D a.ρ a.ker a.c

def setup := Factor.setup a.j.size * a.j.size ^ a.j.Inner.operation

theorem full_eq : a.full = .charge a.setup
    (a.sweep.bind (a.D a.z.p.action a.z.p.kernel)) := rfl

theorem full_run : a.full.run a.j.g = a.last.run a.j.g := by
  rw [full_eq, Query.run, Query.run_bind]
  rfl

theorem full_requests :
    a.full.requests a.j.g = a.sweep.requests a.j.g ++ a.last.requests a.j.g := by
  rw [full_eq, Query.requests, Query.requests_bind]
  rfl

theorem full_cost : a.full.localCost a.j.g =
    a.setup + (a.sweep.localCost a.j.g + a.last.localCost a.j.g) := by
  rw [full_eq, Query.localCost, Query.localCost_bind]
  rfl

theorem setup_pos : 1 ≤ a.setup := by
  have h : 0 < a.j.size := lt_of_lt_of_le (by decide) (a.j.t.min_measure a.j.extended)
  exact Nat.mul_pos (Nat.pow_pos h) (Nat.pow_pos h)

theorem parent_small : SmallCells a.j.w.p a.parents :=
  a.z.p.advance_compact a.j.scope a.pair a.j.g
    (fun _ _ => a.j.scope.gather_compact _ a.j.g)

theorem parent_entry (b e : a.Parent) : a.parents b e = (a.cell b e).run a.j.g :=
  matrix_apply _ _ _ _

theorem labels_bound : a.z.reps.length ≤ a.j.size ^ 4 := by
  have h : a.z.reps.length ≤ a.j.t.measure a.j.R ^ 14 := by
    rw [Transversal.Job.reps, Transversal.Job.L, Factor.count,
      Pull.order (imageProjection a.j).project (imageProjection a.j).onto,
      ← a.B.width_exact a.U a.chief.strict.le]
    exact (a.B.width_le_card a.U a.chief.strict.le).trans a.small
  exact (h.trans a.j.enlarged).trans (Nat.le_self_pow (by decide) _)

end Round

end GI.Enumeration.Table.Lower

/-!
# Local correctness obligations for a queued child

A valid job supplies two independent executions. The first returns a
grid of constraints. Prepending the second payload gives a complete
child input with its own controller tag. Neither execution can observe
a particular value of the suspended return stack.
-/

namespace GI.Enumeration.Table.Lower.Segments

open GI.Quartic.Table.Lower.Segments

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Affine GI.RAM.First.Sweep GI.Tables

abbrev Request {r : Rates} (j : Case r) := j.Inner.Request j.extended j.t

def Valid (deg k : ℕ) {r : Rates} (I : Block) (j : Case r) (C : Control.Code)
    (N : ℕ) (a : GI.Quartic.Table.Lower.Segments.Task (Request j)) : Prop :=
  match a.item with
  | none => a.reply = [false] ∧ a.log = []
  | some (u,v) =>
    ∃ (z : Bits) (qs rs : List (Request j)) (p q : ℕ),
      a.log = qs ++ rs ∧ p + q ≤ a.fee ∧ z.length ≤ N ∧
      (∀ t, (localPort (deg+15)).prepared j.d t →
        t.reg (30+deg) = Orbits.bits j.w j.h j.hf →
        t.reg (42+deg) = (adjustInput j.x).reverse →
        LocalRun (j.port k) I (t.set 0 u) (t.set 0 z) qs p) ∧
      (∀ t, j.Ready deg t →
        Control.Moves deg C (j.port k) (t.set 0 (v ++ z))
          (t.set 0 (Control.back a.reply)) rs q)

end GI.Enumeration.Table.Lower.Segments

/-!
# One active trial

The imposed constraints produce the grid for a recursive call on the
conjugation action. The order of the two request lists is fixed. The
first charge on the grid pays for one extra unit in the child's bound.
-/

namespace GI.Enumeration.Table.Lower.Round

open GI.RAM GI.RAM.First.Affine GI.Tables GI.Tables.Fixed
open GI.RAM.First.Quartic.LowerOps (conditions)

variable {r : Rates} (a : Round r)
    (b : a.Parent) (u : a.j.x.acting) (i : a.Index)

abbrev target := OrbitLayer.target a.z.L u i

def terms := conditions a.z b (a.target u i)

def impose := ImposeBlock.call a.j (a.terms b u i)

def table := (a.impose b u i).run a.j.g

def child := a.D a.z.conj a.conj_kernel (a.table b u i)

def prepFee :=
  a.z.reps.length ^ 2 * OrbitLayer.prepareUnits a.n a.z.reps.length a.j.w.p *
    a.j.size ^ a.j.Inner.operation

theorem trial_eq : a.trial b u i =
    (Query.charge a.prepFee (a.impose b u i)).bind fun grid =>
      (a.D a.z.conj a.conj_kernel grid).bind fun z => .done (shift (a.target u i) z) := rfl

theorem triple (p q : a.Index) : (a.terms b u i p q).length = 3 := rfl

theorem small_terms (p q : a.Index) : ∀ z ∈ a.terms b u i p q, Compact a.j.w.p z := by
  let _ := a.z.A.membership a.j.scope
  exact a.z.p.constraints_compact a.j.scope a.z.L b a.c (a.target u i) a.compact p q

theorem small_table : SmallCells a.j.w.p (a.table b u i) :=
  matrix_compact _ _ (fun _ _ => a.j.scope.impose_compact _ _ _ _ _)

theorem small_child : Compact a.j.w.p ((a.child b u i).run a.j.g) :=
  a.short _ _ _

theorem trial_run : (a.trial b u i).run a.j.g =
    shift (a.target u i) ((a.child b u i).run a.j.g) := by
  rw [trial_eq, Query.run_bind, Query.run, Query.run_bind, Query.run]
  rfl

theorem trial_log : (a.trial b u i).requests a.j.g =
    (a.impose b u i).requests a.j.g ++ (a.child b u i).requests a.j.g := by
  rw [trial_eq, Query.requests_bind, Query.requests, Query.run, Query.requests_bind,
    Query.requests, List.append_nil]
  rfl

theorem trial_fee : (a.child b u i).localCost a.j.g + 1 ≤
    (a.trial b u i).localCost a.j.g := by
  have hl : 0 < a.z.reps.length := a.z.L.positive
  have hN : 0 < a.j.size := lt_of_lt_of_le (by decide) (a.j.t.min_measure a.j.extended)
  have hpos : 1 ≤ a.prepFee :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hl)
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))) (Nat.pow_pos hN)
  rw [trial_eq, Query.localCost_bind, Query.localCost, Query.run, Query.localCost_bind,
    Query.localCost, Nat.add_zero, Nat.add_comm _ 1]
  exact Nat.add_le_add_right (hpos.trans (Nat.le_add_right _ _)) _

end GI.Enumeration.Table.Lower.Round
