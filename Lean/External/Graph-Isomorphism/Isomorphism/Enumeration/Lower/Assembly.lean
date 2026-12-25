module

public import Isomorphism.Enumeration.Radical.Packet
public import Isomorphism.Enumeration.Lower.Series
public import Isomorphism.Enumeration.Tables.Prepared
public import Isomorphism.Enumeration.Lower.Encoding
public import GIMachine.First.Stage.Price

@[expose] public section

/-!
# A listed header for every adjusted residual

The textual representation of the paired action is computed from the
adjusted table. Its generator order agrees with the projected action
on the original residual scope.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Enumeration

open GI.RAM GI.RAM.Formula GI.Tables GI.Tables.Fixed.Enumeration
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {d p : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}
    (r : Rates) (hd : 5 ≤ d) (x : Tables.Residual R t 10)

theorem raw_columns {H : Type} [Group H] {n : ℕ}
    (gs : List H) (a : H →* Faithful.Perm p) (f : H →* Faithful.Perm n) :
    ((gs.map (a.prod f.rangeRestrict)).map (fun g => (g.1,g.2.val))) =
      gs.map (a.prod f) := by
  rw [List.map_map]
  rfl

private theorem remap {H K : Type} [Group H] [Group K] {n : ℕ}
    (gs : List H) (a : H →* Faithful.Perm p) (f : H →* K)
    (ρ : RightAction K (Fin n)) (u : ℕ) :
    ((gs.map (a.prod f)).map (fun g => (g.1,(GI.Tables.Fixed.Quartic.Copies.points ρ u).toPerm g.2))) =
      gs.map (a.prod (GI.Tables.Fixed.Quartic.Copies.points (ρ.comap f) u).toPerm) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  apply congrArg (fun y => (a g,y))
  apply Equiv.ext
  intro j
  change Label.Columns.tag (Label.Columns.column j) (ρ.act (Label.Columns.point j) (f g)⁻¹) =
    Label.Columns.tag (Label.Columns.column j) (ρ.act (Label.Columns.point j) (f g⁻¹))
  rw [map_inv]

def job : First.Enumeration.Labels.Job where
  y := request hd x
  p := p
  gens := x.scope.base.gens.map (x.scope.base.action.prod (Fixed.task x).projection.project)
  first := rfl
  columns := congrArg (Packet.columnCodec p x.degree).list.put
    (raw_columns x.scope.base.gens x.scope.base.action x.action.toPerm)

private theorem labels {H K : Type} [Group H] [Group K]
    (gs : List H) (a : H →* Faithful.Perm p) (f : H →* K)
    (M : Label.Marking K) (u : ℕ) :
    let n := (u + 1) * M.n
    let wrap := fun l => Codec.nat.put p ++ (Codec.nat.put n ++ (Codec.nat.put M.m ++
      ((Codec.nat.vector n).put (fun i => (M.layer.parent (Label.Columns.point i)).val) ++
       (Packet.columnCodec p n).list.put l)))
    wrap ((gs.map (a.prod f)).map (fun g => (g.1,(GI.Tables.Fixed.Quartic.Copies.points M.points u).toPerm g.2))) =
      wrap (gs.map (a.prod (GI.Tables.Fixed.Quartic.Copies.points (M.points.comap f) u).toPerm)) := by
  intro n wrap
  exact congrArg wrap (remap gs a f M.points u)

set_option maxHeartbeats 900000 in
theorem job_header :
    (job hd x).header r = header r hd x := by
  dsimp only [First.Enumeration.Labels.Job.header,First.Enumeration.Labels.Job.count,
    First.Enumeration.Labels.Job.marks,First.Enumeration.Labels.Job.radical,
    First.Enumeration.Labels.Job.pairs,First.Enumeration.Labels.Job.row,job,request,header,marks,points]
  have hh := labels (K := ↥(Fixed.task x).image.P) x.scope.base.gens x.scope.base.action
    (Fixed.task x).projection.project (marks r hd x) (Fixed.Enumeration.width d)
  dsimp only [marks] at hh
  exact hh

theorem header_length :
    (header r hd x).length ≤ First.Enumeration.Labels.factor r *
      (reserve x) ^ First.Enumeration.Labels.power r := by
  rw [← job_header]
  exact First.Enumeration.Labels.length r (job hd x)

def headerSpec : GI.Enumeration.Table.Header r where
  word hd x := header r hd x
  A := First.Enumeration.Labels.factor r
  b := First.Enumeration.Labels.power r
  length hd x _ := header_length r hd x

theorem header_run (k : ℕ) (s : State) (hs : First.high k s)
    (hw : s.reg 0 = prepared x r) :
    RunsTo (First.Enumeration.Labels.program r k) s (s.set 0 (header r hd x))
      ((First.Enumeration.Labels.build r).A * ((prepared x r).length + 1) ^
        (First.Enumeration.Labels.build r).b) := by
  rw [← job_header]
  exact (First.Enumeration.Labels.build r).run k (job hd x) s hs hw

section Formula

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)] {d p : α → ℕ}
    {R : ∀ i, Numbered (d i) (p i) (G i)} {t : ∀ i, Tables.Input (G i)}
    (hd : ∀ i, 5 ≤ d i) (x : ∀ i, Tables.Residual (R i) (t i) 10)

theorem header_word (h : Word Γ (fun i => prepared (x i) r)) :
    Word Γ (fun i => header r (hd i) (x i)) :=
  (First.Enumeration.Labels.header r (fun i => job (hd i) (x i)) h).congr
    (fun i => job_header r (hd i) (x i))

theorem framed_word (h : Word Γ (fun i => prepared (x i) r)) :
    Word Γ (fun i => framed r (hd i) (x i)) := by
  have hw := header_word r hd x h
  exact hw.length.put.append hw

end Formula

end GI.Graph.FirstPlans.Frame.Layers.Enumeration

end

/-!
# Executing the prepared series with the original request alphabet

A uniform multiplier pays every loop iteration. The resulting local
bound is linear in the cost of the actual traversal. Reindexing the
questions to the physical port preserves both this cost and the
entire ordered trace.
-/

namespace GI.Enumeration.Table.Lower

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Affine GI.RAM.First.Sweep GI.Tables GI.Tables.Fixed

namespace Case

variable {r : Rates} (j : Case r) (H : Header r)

def start :=
  j.input H (Node.bot j.image) (j.path j.prepared.path) j.x.action j.x.restricted

def D := Fixed.Enumeration.assemble j.main (x := j.image) j.proj j.scope (Fixed.Enumeration.baseRates r j.d)
  j.t j.hd j.prepared.z j.prepared.path j.x.action (task j.x).low_eq.le j.x.restricted

theorem D_eq : j.D = Fixed.Enumeration.traverse j.main r j.hd j.x j.prepared := rfl

theorem fit_root : j.Fits (Node.bot j.image) (j.path j.prepared.path) := by
  have fit := j.fit_initial
  revert fit
  generalize j.prepared.path = p
  cases p <;> exact id

theorem size_ok : j.x.degree ≤ j.size ^ 4 :=
  ((j.rows.trans (Power.original j.R j.t 13))).trans (Nat.le_self_pow (by decide) _)

end Case

namespace Stage

variable {deg k : ℕ} {r : Rates} {H : Header r} (P : Stage deg k H) (V : UpperBlock deg k H)

def factor (j : Case r) := P.A * j.M ^ P.b + (15 + V.A * j.N ^ V.b)

theorem full (j : Case r) :
    j.Executes deg k H (P.code V) (P.factor V j) (Node.bot j.image)
      (j.path j.prepared.path)
      (Fixed.Enumeration.assemble j.main (x := j.image) j.proj j.scope (Fixed.Enumeration.baseRates r j.d)
        j.t j.hd j.prepared.z j.prepared.path) := by
  have ht : j.Executes deg k H (P.code V) (P.factor V j) j.z.base [] j.High :=
    j.top V (P.code V) rfl (Nat.le_add_left _ _)
  have small := j.small
  simp only [Case.High, Case.z] at ht
  simp only [Case.z] at small
  intro n ρ hb c hn hm hc s ready _ _ _ next
  exact P.interval V j (F := P.factor V j) j.prepared.z j.prepared.path small
    (Nat.le_add_right _ _) j.fit_root ht ρ hb c hn hm hc s ready next

theorem run_loop (j : Case r) (s : State) (hs : j.Ready deg s)
    (empty : s.reg (Control.stack deg) = []) :
    LocalRun (j.port k) (Control.program deg (P.code V)) (s.set 0 (j.start H))
      (s.set 0 (j.answer (j.D.run j.g)))
      (j.D.requests j.g) (P.factor V j * (j.D.localCost j.g + 1) + 14) := by
  simp only [Case.D, Case.start]
  exact Control.finish empty
    (P.full V j j.x.action (task j.x).low_eq.le j.x.restricted (j.x.p.positive _) j.size_ok
      (j.x.restricted_small j.hx.2) s hs)

end Stage

end GI.Enumeration.Table.Lower

/-!
# Starting the lower loop from the prepared packet

Read the recorded endpoints, prepend the trivial endpoint and retain
the adjusted table. The controller goes straight to the upper routine
if there is no strict step. All fields are computed from the input.
-/

noncomputable section

namespace GI.Enumeration.Table.Lower

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine
open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Tables GI.Tables.Fixed

namespace Case

variable {r : Rates} (j : Case r)

abbrev request := Layers.Enumeration.request j.hd j.x

theorem series_path {U : Node j.image} (p : Fixed.Enumeration.Interval j.image U) :
    First.Enumeration.series p = (Codec.permutation j.image.b).list.list.put (j.path p) := by
  cases p <;> rfl

variable {α : Type} {Γ : Context α} (y : α → Case r)

theorem reserve_num (hw : Word Γ (fun i => (y i).initial))
    (table : Word Γ (fun i => adjustOutput (y i).x)) :
    Num Γ (fun i => (y i).N) := by
  have h₀ : Num Γ (fun i => workScale (y i).d) :=
    hw.headField.congr (fun _ => field_zero _ _)
  have h₁ : Num Γ (fun i => (y i).d) :=
    (hw.field (Num.const _ 1)).congr
      (fun _ => by rw [initial, Layers.Enumeration.prepared, field_succ, field_zero])
  have h₂ : Num Γ (fun i => (y i).t.measure (y i).R) :=
    (hw.field (Num.const _ 2)).congr
      (fun _ => by rw [initial, Layers.Enumeration.prepared, field_succ, field_succ, field_zero])
  apply ((((h₀.add (h₂.sub (Num.const _ 16))).add h₁).add table.length).add (Num.const _ 2)).congr
  intro i
  rw [Tables.Input.measure, Nat.add_sub_cancel_left]
  rfl

theorem prepend_bottom {l : ∀ i, (y i).Path}
    (hw : Word Γ (fun i => (Codec.permutation (y i).image.b).list.list.put (l i))) :
    Word Γ (fun i => (y i).endpoints (Node.bot (y i).image) (l i)) := by
  have count : Num Γ (fun i => (l i).length) :=
    hw.headField.congr (fun _ => field_zero _ _)
  have data : Word Γ (fun i => (l i).flatMap (Codec.permutation (y i).image.b).list.put) :=
    (hw.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  apply ((count.add (Num.const _ 1)).put.append ((Word.bit _ false).append data)).congr
  intro i
  rfl

theorem entry_word (hw : Word Γ (fun i => (y i).initial)) :
    Word Γ (fun i => (y i).start (Layers.Enumeration.headerSpec r)) := by
  let f := fun i => (y i).request
  obtain ⟨size, rest⟩ := First.Enumeration.Request.after_header r f hw
  obtain ⟨prof, table⟩ := First.Enumeration.Request.suffix r f hw
  have series : Word Γ (fun i => First.Enumeration.series (y i).prepared.path) :=
    (Restrict.before_word rest (prof.append table)).congr (fun _ => Restrict.before_append _ _)
  have hdr : Word Γ (fun i => (Layers.Enumeration.headerSpec r).framed (y i).hd (y i).x) :=
    Layers.Enumeration.framed_word r (fun i => (y i).hd) (fun i => (y i).x) hw
  apply payload_word (B := fun i => Node.bot (y i).image)
    (xs := fun i => (y i).path (y i).prepared.path)
    (ρ := fun i => (y i).x.action) (c := fun i => (y i).x.restricted)
    hdr (reserve_num y hw table) size _ table table
  exact prepend_bottom y (series.congr fun i => (y i).series_path _)

def entry (r : Rates) : Level.Routine (@initial r) (fun j => j.start (Layers.Enumeration.headerSpec r)) :=
  Level.compile (entry_word id (Restrict.input _))

theorem entry_run (deg : ℕ) (s : State) (hs : (localPort (deg + 13)).prepared j.d s) :
    RunsTo ((entry r).code (deg + 13)) (s.set 0 j.initial)
      (s.set 0 (j.start (Layers.Enumeration.headerSpec r)))
      ((entry r).A * (j.initial.length + 1) ^ (entry r).b) := by
  have hh : high (deg + 13) (s.set 0 j.initial) := fun i hi => by
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1 i (.inr hi)
  have h := (entry r).run _ j _ hh (State.set_here ..)
  rwa [State.set_set] at h

end Case

end GI.Enumeration.Table.Lower

end

/-!
# The lower loop at the physical request port

The true command is the resized traversal. Enlarging its mathematical
presentation for the intermediate induction inserts no physical calls.
The local fee below includes the parsing routine and the final return.
-/

noncomputable section

namespace GI.Enumeration.Table.Lower

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Affine GI.RAM.First.Sweep GI.Tables GI.Tables.Fixed

variable {deg k d : ℕ} {r : Rates}

namespace Case

variable (main : GI.CFSG.Factors) (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (callerRates r))
    (hv : ∀ q : w.FirstTask h hf (callerRates r), q.val.Good w.p (f q))
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10) (hx : x.Valid)

def fromPort : Case r where
  main := main
  d := d
  hd := hd
  w := w
  h := h
  hf := hf
  x := x
  hx := hx
  g := Primitive.Affine.answers w h hf (r := Fixed.Enumeration.innerRates r d) f
  valid := Primitive.Affine.answers_good w h hf (r := Fixed.Enumeration.innerRates r d) f hv

theorem transfer {s u : State} {block : Block} {n : ℕ}
    (run : let j := fromPort main hd w h hf f hv x hx
      LocalRun (j.port k) block s (u.set 0 (j.answer (j.D.run j.g))) (j.D.requests j.g) n) :
    LocalRun (Resolve.rawPort k w h hf f) block s
      (u.set 0 (AdjustedBlock.answer x ((visit main r hd x).run f))) ((visit main r hd x).requests f) n := by
  let j := fromPort main hd w h hf f hv x hx
  have hr : (visit main r hd x).run f = j.D.run j.g := by
    rw [D_eq]
    exact Power.resize_run (w.firstBase h hf) (Fixed.Enumeration.innerRates r d)
      (w.firstTable h hf) 13 (Power.size (w.firstBase h hf) (w.firstTable h hf) 13)
      (Fixed.Enumeration.traverse main r hd x j.prepared) f
  rw [hr]
  have hq : (visit main r hd x).requests f =
      (Primitive.Affine.resize w h hf (r := Fixed.Enumeration.innerRates r d) j.D).requests f := by
    rw [D_eq]
    rfl
  rw [hq]
  exact Primitive.Affine.transfer w h hf (r := Fixed.Enumeration.innerRates r d) f j.D run

theorem local_cost :
    let j := fromPort main hd w h hf f hv x hx
    j.D.localCost j.g = (visit main r hd x).localCost f := by
  intro j
  rw [D_eq]
  exact (Power.resize_cost (w.firstBase h hf) (Fixed.Enumeration.innerRates r d)
    (w.firstTable h hf) 13 (Power.size (w.firstBase h hf) (w.firstTable h hf) 13)
    (Fixed.Enumeration.traverse main r hd x j.prepared) f).symm

end Case

namespace Stage

variable (P : Stage deg k (Layers.Enumeration.headerSpec r))
    (V : UpperBlock deg k (Layers.Enumeration.headerSpec r))

def program : Block :=
  .seq (.basic ((Case.entry r).code (deg + 13))) (Control.program deg (P.code V))

def fee (j : Case r) :=
  1 + (Case.entry r).A * (j.initial.length + 1) ^ (Case.entry r).b +
    (P.factor V j * (j.D.localCost j.g + 1) + 14)

theorem physical (main : GI.CFSG.Factors) (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (callerRates r))
    (hv : ∀ q : w.FirstTask h hf (callerRates r), q.val.Good w.p (f q))
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10) (hx : x.Valid)
    (s : State) (hs : (localPort (deg + 13)).prepared d s)
    (ht : s.reg (30 + deg) = Orbits.bits w h hf)
    (hw : s.reg (42 + deg) = (adjustInput x).reverse) :
    LocalRun (Resolve.rawPort k w h hf f) (P.program V) (s.set 0 (Layers.Enumeration.prepared x r))
      (s.set 0 (AdjustedBlock.answer x ((visit main r hd x).run f))) ((visit main r hd x).requests f)
      (P.fee V (Case.fromPort main hd w h hf f hv x hx)) := by
  let j := Case.fromPort main hd w h hf f hv x hx
  obtain ⟨ready, empty⟩ := Case.Ready.start (j := j) hs ht hw
  exact Case.transfer main hd w h hf f hv x hx
    (LocalRun.after (j.entry_run deg s hs) (P.run_loop V j s ready empty))

end Stage

end GI.Enumeration.Table.Lower

end

/-!
# The prepared table from a single chief stage and the upper solver

The polynomial covers the exact recorded series, the entry conversion,
every nested call, every stack return and final removal of the loop tag.
The program for all these steps is independent of the runtime degree.
-/

noncomputable section

namespace GI.Enumeration.Table.Lower.Stage

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.RAM.First GI.Tables GI.Tables.Fixed

variable {deg k : ℕ} {r : Rates} (P : Stage deg k (Layers.Enumeration.headerSpec r))
    (V : UpperBlock deg k (Layers.Enumeration.headerSpec r))

def width (deg : ℕ) (r : Rates) (N : ℕ) :=
  N + (N + First.Enumeration.Launch.coefficient deg r * N ^ First.Enumeration.Launch.exponent deg r) + 2

def work (r : Rates) (N : ℕ) := (Fixed.Enumeration.priceScale r).eval N (16 + N)

def limit (N : ℕ) :=
  let m := width deg r N
  1 + (Case.entry r).A * m ^ (Case.entry r).b +
    ((P.A * m ^ P.b + (15 + V.A * N ^ V.b)) * (work r N + 1) + 14)

theorem limit_poly : Poly (P.limit V) := by
  have hm : Poly (width deg r) :=
    (Poly.input.add (Poly.input.add ((Poly.const _).mul
      (First.Stage.power Poly.input _)))).add (Poly.const _)
  have hw : Poly (work r) := (First.Stage.power Poly.input _).mul
    (First.Stage.power ((Poly.const _).add Poly.input) _)
  have hf := ((Poly.const P.A).mul (First.Stage.power hm P.b)).add
    ((Poly.const 15).add ((Poly.const V.A).mul (First.Stage.power Poly.input V.b)))
  exact ((Poly.const _).add ((Poly.const _).mul (First.Stage.power hm _))).add
    ((hf.mul (hw.add (Poly.const _))).add (Poly.const _))

theorem limit_bound : ∃ A b : ℕ, ∀ n, 0 < n → P.limit V n ≤ A * n ^ b := by
  obtain ⟨a,b,h⟩ := P.limit_poly V
  refine ⟨a * 2 ^ b, b, fun n hn => (h n).trans ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem width_bound (j : Case r) (s : State) (hs : (localPort (deg + 13)).prepared j.d s)
    (ht : s.reg (30 + deg) = Orbits.bits j.w j.h j.hf) : j.M ≤ width deg r j.N := by
  have run := Layers.Enumeration.prepare_set j.hd j.x deg r s hs ht
  have h := Driver.register_length run 0
  rw [State.set_here, State.set_here] at h
  have hh : (adjustOutput j.x).length ≤ j.N := by unfold Case.N Layers.Enumeration.reserve; omega
  exact Nat.add_le_add_right (Nat.add_le_add_left (h.trans (Nat.add_le_add_right hh _)) _) _

theorem fee_bound (j : Case r) (hm : j.M ≤ width deg r j.N)
    (hd : j.D.localCost j.g ≤ work r j.N) : P.fee V j ≤ P.limit V j.N := by
  have hi : j.initial.length + 1 ≤ width deg r j.N :=
    le_trans (show _ ≤ j.M by unfold Case.M; omega) hm
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hi _)) _) (Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)) _)
      (Nat.add_le_add_right hd _)) _)

theorem certified : ∃ B : PreparedBlock deg k r, B.code = P.program V := by
  obtain ⟨A,b,bound⟩ := P.limit_bound V
  refine ⟨⟨P.program V, A, b, ?_⟩, rfl⟩
  intro main d hd w h hf f hv x hx s hs ht hw
  let j := Case.fromPort main hd w h hf f hv x hx
  have scale : workScale j.d ≤ j.N := by unfold Case.N Layers.Enumeration.reserve; omega
  have price : j.D.localCost j.g ≤ work r j.N := by
    apply le_trans (Case.local_cost main hd w h hf f hv x hx).le
    exact (visit_within main r hd x f hx.2).1.trans
      ((Fixed.Enumeration.priceScale r).monotone scale j.bound)
  exact (P.physical V main hd w h hf f hv x hx s hs ht hw).mono
    ((P.fee_bound V j (width_bound j s hs ht) price).trans (bound _ j.nonzero))

def prepared : PreparedBlock deg k r := (P.certified V).choose

theorem prepared_code : (P.prepared V).code = P.program V := (P.certified V).choose_spec

end GI.Enumeration.Table.Lower.Stage

end
