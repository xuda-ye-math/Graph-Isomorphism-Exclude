module

public import Isomorphism.Enumeration.Lower.Operations
public import Isomorphism.Enumeration.Lower.Encoding

@[expose] public section

/-!
# Ordered task list for the lower sweep

Each position consists of a parent pair and a target label. A missing
alignment reserves one empty reply per label and makes no calls.
Hence the response offsets depend only on the three loop dimensions.
-/

namespace GI.Enumeration.Table.Lower.Round

open GI.Tables GI.Tables.Fixed GI.RAM GI.RAM.First.Affine
open GI.Quartic.Table.Lower.Segments (Item)

variable {r : Rates} (a : Round r) (H : Header r) (E F : ℕ)
    (b e : a.Parent) (i : a.Index)

def slot : Item :=
  match a.align b e with
  | none => none
  | some t => some (ImposeBlock.input a.j (a.terms b t.rep i),
      a.j.childPrefix H a.U a.xs a.z.conj)

def raw : a.Reply :=
  match a.align b e with
  | none => none
  | some t => (a.child b t.rep i).run a.j.g

def log : List a.Q :=
  match a.align b e with
  | none => []
  | some t => (a.trial b t.rep i).requests a.j.g

def cost : ℕ :=
  match a.align b e with
  | none => 0
  | some t => (a.trial b t.rep i).localCost a.j.g

def task : GI.Quartic.Table.Lower.Segments.Task a.Q where
  item := a.slot H b e i
  reply := a.j.answer (a.raw b e i)
  log := a.log b e i
  fee := E + F * a.cost b e i

def tasks : List (GI.Quartic.Table.Lower.Segments.Task a.Q) :=
  (Layer.pairs a.z.p.count).flatMap fun p =>
    (List.finRange a.z.reps.length).map (a.task H E F p.1 p.2)

def items : List Item :=
  (Layer.pairs a.z.p.count).flatMap fun p =>
    (List.finRange a.z.reps.length).map (a.slot H p.1 p.2)

theorem tasks_items : (a.tasks H E F).map GI.Quartic.Table.Lower.Segments.Task.item = a.items H := by
  rw [tasks, List.map_flatMap, items]
  apply List.flatMap_congr
  intro p _
  rw [List.map_map]
  rfl

theorem reply_length : (a.j.answer (a.raw b e i)).length ≤ Case.budget H a.j.M := by
  have small : Compact a.j.w.p (a.raw b e i) := by
    unfold raw
    split
    · intro z hz
      contradiction
    exact a.small_child _ _ _
  exact (Nat.le_succ _).trans (a.j.answer_length H _ small)

theorem output_length (u : a.j.x.acting) :
    (ImposeBlock.output a.j (a.table b u i)).length ≤ Case.budget H a.j.M := by
  have h := a.j.input_length H a.U a.xs a.z.conj (a.table b u i)
    a.fits.tail a.labels_bound (a.small_table b u i)
  rw [← a.j.childPrefix_eq, List.length_append] at h
  omega

variable {deg k : ℕ} (I : ImposeBlock deg k r) {C : Control.Code} {N : ℕ}

theorem valid (bound : Case.budget H a.j.M ≤ N) (size : I.A * a.j.N ^ I.b ≤ E)
    (tail : a.j.Executes deg k H C F a.U a.xs a.D) :
    Segments.Valid deg k I.code a.j C N (a.task H E F b e i) := by
  simp only [Segments.Valid, task, slot, raw, log, cost]
  cases a.align b e with
  | none => exact ⟨rfl, rfl⟩
  | some t =>
    refine ⟨ImposeBlock.output a.j (a.table b t.rep i),
      (a.impose b t.rep i).requests a.j.g, (a.child b t.rep i).requests a.j.g,
      I.A * a.j.N ^ I.b, F * ((a.child b t.rep i).localCost a.j.g + 1),
      a.trial_log _ _ _, Nat.add_le_add size (Nat.mul_le_mul_left _ (a.trial_fee _ _ _)),
      (a.output_length H b i t.rep).trans bound, ?_, ?_⟩
    · exact I.run a.j _ a.z.L.positive a.labels_bound (a.triple _ _ _) (a.small_terms _ _ _)
    intro s ready
    change Control.Moves _ _ _ (s.set 0 (a.j.childPrefix H a.U a.xs a.z.conj ++
      ImposeBlock.output a.j (a.table b t.rep i))) _ _ _
    rw [a.j.childPrefix_eq]
    intro _ _ _ next
    exact tail a.z.conj a.conj_kernel _ a.z.L.positive a.labels_bound
      (a.small_table _ _ _) s ready next

theorem tasks_valid (bound : Case.budget H a.j.M ≤ N) (size : I.A * a.j.N ^ I.b ≤ E)
    (tail : a.j.Executes deg k H C F a.U a.xs a.D) :
    ∀ t ∈ a.tasks H E F, Segments.Valid deg k I.code a.j C N t := by
  intro t ht
  obtain ⟨p, _, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht
  exact a.valid H E F _ _ l I bound size tail

end GI.Enumeration.Table.Lower.Round

/-!
# Selecting a raw child reply

Every pair contributes the same number of slots, including a failed
slot for every cursor on an unreachable pair. Individual slots may have
different bit lengths. Skip complete projected cosets, in row-major
order, before reading the selected record.
-/

namespace GI.Enumeration.Table.Lower

open GI.Tables GI.RAM GI.RAM.Formula
open GI.RAM.First.Restrict GI.RAM.First.Listed.Merge

variable {r : Rates} {m l : ℕ}

def replies (j : Case r) (raw : Fin m → Fin m → Fin l → Answer j.x.acting) :=
  (Layer.pairs m).flatMap fun ab => (List.finRange l).flatMap fun k =>
    j.answer (raw ab.1 ab.2 k)

private theorem skip_chunk {p n q : ℕ} (f : Fin n → Bits)
    (hf : ∀ i t, (dropCell p)^[q] (f i ++ t) = t) (s : List (Fin n)) (t : Bits) :
    (dropCell p)^[q*s.length] (s.flatMap f ++ t) = t := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.length_cons, Nat.mul_succ, Function.iterate_add_apply, List.flatMap_cons,
      List.append_assoc, hf, ih]

private theorem skip_to {p n q : ℕ} (f : Fin n → Bits)
    (hf : ∀ i t, (dropCell p)^[q] (f i ++ t) = t) (a : Fin n) (t : Bits) :
    ∃ u, (dropCell p)^[q*a.val] ((List.finRange n).flatMap f ++ t) = f a ++ u := by
  let s := List.finRange n
  have ha : a.val < s.length := by simp [s]
  refine ⟨(s.drop (a.val+1)).flatMap f ++ t, ?_⟩
  have d := congrArg (List.flatMap f) (List.take_append_drop a.val s)
  rw [List.flatMap_append, List.drop_eq_getElem_cons ha, List.flatMap_cons,
    show s[a.val] = a by simp [s]] at d
  rw [← show _ = (List.finRange n).flatMap f from d, List.append_assoc, List.append_assoc]
  have h := skip_chunk f hf (s.take a.val) (f a ++ ((s.drop (a.val+1)).flatMap f ++ t))
  rwa [List.length_take_of_le ha.le] at h

theorem reply_eq (j : Case r) (raw : Fin m → Fin m → Fin l → Answer j.x.acting)
    (a b : Fin m) (k : Fin l) :
    entry j.w.p (Codec.nat.put 0 ++ replies j raw)
      (k.val + (l*b.val + l*m*a.val)) = j.answer (raw a b k) := by
  let cell := fun u v t => j.answer (raw u v t)
  let pair := fun u v => (List.finRange l).flatMap (cell u v)
  let row := fun u => (List.finRange m).flatMap (pair u)
  have c (u v i) (t : Bits) : (dropCell j.w.p)^[1] (cell u v i ++ t) = t :=
    skips_cell _ ((raw u v i).map (GeneratorCoset.project j.x.scope.base.action)) t
  have d (u v) (t : Bits) : (dropCell j.w.p)^[l] (pair u v ++ t) = t := by
    simpa only [List.length_finRange, one_mul] using
      skip_chunk _ (c u v) (List.finRange l) t
  have e (u) (t : Bits) : (dropCell j.w.p)^[l*m] (row u ++ t) = t := by
    simpa only [List.length_finRange] using skip_chunk _ (d u) (List.finRange m) t
  have hr : replies j raw = (List.finRange m).flatMap row := by
    simp only [replies, Layer.pairs, List.product, List.flatMap_assoc, List.flatMap_map]
    rfl
  obtain ⟨t₁, h₁⟩ := skip_to _ e a []
  obtain ⟨t₂, h₂⟩ := skip_to _ (d a) b t₁
  obtain ⟨t₃, h₃⟩ := skip_to _ (c a b) k t₂
  rw [List.append_nil] at h₁
  rw [one_mul] at h₃
  rw [entry, vectorSuffix, after_one, hr, Function.iterate_add_apply,
    Function.iterate_add_apply, h₁, h₂, h₃]
  exact record_eq j.x.scope.base (raw a b k) t₃

theorem reply_word {α : Type} {Γ : Context α} {m l : α → ℕ} (j : α → Case r)
    (raw : ∀ i, Fin (m i) → Fin (m i) → Fin (l i) → Answer (j i).x.acting)
    {a b : ∀ i, Fin (m i)} {k : ∀ i, Fin (l i)}
    (hp : Num Γ (fun i => (j i).w.p)) (hm : Num Γ m) (hl : Num Γ l)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    (hk : Num Γ (fun i => (k i).val))
    (hw : Word Γ (fun i => replies (j i) (raw i))) :
    Word Γ (fun i => (j i).answer (raw i (a i) (b i) (k i))) :=
  (entry_word hp ((Num.const Γ 0).put.append hw)
    (hk.add ((hl.mul hb).add ((hl.mul hm).mul ha)))).congr (fun i =>
      reply_eq (j i) (raw i) (a i) (b i) (k i))

end GI.Enumeration.Table.Lower

/-!
# The request and time accounts of the scheduled jobs

The list of jobs has precisely the requests of the parent sweep.
A constant allowance is made for every slot, but the recursive
multiplier is charged only on successful trials.
-/

namespace GI.Enumeration.Table.Lower.Round

open GI.Tables GI.Tables.Fixed

variable {r : Rates} (a : Round r) (H : Header r) (E F : ℕ)

theorem tasks_reply :
    (a.tasks H E F).flatMap GI.Quartic.Table.Lower.Segments.Task.reply = replies a.j a.raw := by
  simp only [tasks, List.flatMap_assoc, List.flatMap_map, replies]
  rfl

theorem tasks_reply_length : ((a.tasks H E F).flatMap GI.Quartic.Table.Lower.Segments.Task.reply).length ≤
    (a.tasks H E F).length * Case.budget H a.j.M := by
  apply Query.flatMap_length_le
  intro t ht
  obtain ⟨p, _, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact a.reply_length H p.1 p.2 i

theorem cell_log (b e : a.Parent) :
    (List.finRange a.z.reps.length).flatMap (a.log b e) =
      (a.cell b e).requests a.j.g := by
  rw [cell, OrbitLayer.align, Query.requests]
  unfold log align
  cases transporter a.j.scope.base a.z.p.action b e with
  | none => simp [Query.requests]
  | some z =>
    change _ = (a.pair b z.rep).requests a.j.g
    rw [pair, Scope.gather, Query.requests, Query.requests_bind, Query.requests,
      List.append_nil, Collect.requests]

theorem tasks_log : (a.tasks H E F).flatMap GI.Quartic.Table.Lower.Segments.Task.log = a.sweep.requests a.j.g := by
  rw [tasks, List.flatMap_assoc, sweep, OrbitLayer.advance, matrix, Query.requests_bind,
    Query.requests, List.append_nil, Collect.requests]
  apply List.flatMap_congr
  intro p _
  rw [List.flatMap_map]
  exact a.cell_log p.1 p.2

theorem cell_cost (b e : a.Parent) :
    ((List.finRange a.z.reps.length).map (a.cost b e)).sum ≤
      (a.cell b e).localCost a.j.g := by
  rw [cell, OrbitLayer.align, Query.localCost]
  apply le_trans _ (Nat.le_add_left _ _)
  unfold cost align
  cases transporter a.j.scope.base a.z.p.action b e with
  | none => simp
  | some z =>
    change _ ≤ (a.pair b z.rep).localCost a.j.g
    rw [pair, Scope.gather, Query.localCost, Query.localCost_bind, Query.localCost,
      Nat.add_zero, Collect.localCost]
    exact Nat.le_add_left _ _

private theorem sum_prices {α : Type} (l : List α) (cost : α → ℕ) :
    (l.map fun i => E + F * cost i).sum = l.length * E + F * (l.map cost).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, List.map_cons,
      List.sum_cons, Nat.mul_add]
    omega

private theorem groups {α β : Type} (l : List α) (jobs : α → List β) (fee : β → ℕ)
    (cost : α → ℕ)
    (h : ∀ i, ((jobs i).map fee).sum ≤ (jobs i).length * E + F * cost i) :
    ((l.flatMap jobs).map fee).sum ≤
      (l.flatMap jobs).length * E + F * (l.map cost).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.length_append, Nat.add_mul,
      List.map_cons, List.sum_cons, Nat.mul_add]
    have := h i
    omega

theorem tasks_fee : ((a.tasks H E F).map GI.Quartic.Table.Lower.Segments.Task.fee).sum ≤
    (a.tasks H E F).length * E + F * a.sweep.localCost a.j.g := by
  rw [sweep, OrbitLayer.advance, matrix, Query.localCost_bind, Query.localCost,
    Nat.add_zero, Collect.localCost, tasks]
  apply groups
  intro p
  rw [List.length_map, List.map_map]
  exact (sum_prices E F _ (a.cost p.1 p.2)).le.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (a.cell_cost p.1 p.2)) _)

end GI.Enumeration.Table.Lower.Round

/-!
# One successful alignment in the lower sweep

The transporter is computed on every parent pair, including failures.
On a successful pair, a transversal cursor determines the exact input
of the conjunction block and the translation applied on return.
-/

namespace GI.Enumeration.Table.Lower.TrialWords

open GI.Tables GI.RAM GI.RAM.Formula
open GI.RAM.First.Affine (visible)
open GI.RAM.First.Quartic.LowerOps (Data)

private theorem selectedTarget {α : Type} {Γ : Context α}
    {z : α → First.Affine.Transversal.Job} (d : Data Γ z)
    (t : ∀ i, GeneratorCoset (z i).H) (k : ∀ i, (z i).L.Index)
    (hs : First.Scan.Table Γ (fun i => (z i).v (t i).rep))
    (hk : Num Γ (fun i => (k i).val)) :
    First.Scan.Table Γ (fun i => (z i).v (Fixed.OrbitLayer.target (z i).L (t i).rep (k i))) :=
  d.target (u := fun i => (t i).rep) (j := k) hs hk

variable {r : Rates} {H : Header r} {α : Type} {Γ : Context α}
    (x : α → Round r) (src : Word Γ (fun i => (x i).input H))

include src

theorem parsed :
    Parsed Γ H (fun i => (x i).j) (fun i => (x i).B)
      (fun i => visible (x i).U :: (x i).xs) (fun i => (x i).ρ) (fun i => (x i).c) :=
  parse src

theorem data : Data Γ (fun i => (x i).z) :=
  (parsed x src).data (fun i => (x i).chief) (fun i => (x i).small)

variable {a b : ∀ i, (x i).Parent}
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))

include ha hb

theorem align : Word Γ (fun i => (x i).j.answer ((x i).align (a i) (b i))) :=
  (data x src).align (a := a) (b := b) ha hb

variable {t : ∀ i, GeneratorCoset (x i).j.x.acting}
    (ht : ∀ i, (x i).align (a i) (b i) = some (t i))
    {k : ∀ i, (x i).Index} (hk : Num Γ (fun i => (k i).val))

include ht in
theorem selected :
    First.Scan.Table Γ (fun i => (x i).z.v (t i).rep) :=
  (data x src).alignRep (a := a) (b := b) (t := t) ha hb ht

include ht hk

theorem target :
    First.Scan.Table Γ (fun i => (x i).z.v (Fixed.OrbitLayer.target (x i).z.L (t i).rep (k i))) :=
  selectedTarget (data x src) t k
    (selected x src (a := a) (b := b) (t := t) ha hb ht) hk

theorem trial : Word Γ (fun i => ImposeBlock.input (x i).j
    ((x i).terms (a i) (t i).rep (k i))) :=
  (data x src).imposeInput (a := a) (u := fun i => (x i).target (t i).rep (k i)) ha
    (target x src (a := a) (b := b) (t := t) (k := k) ha hb ht hk)

theorem shift (hz : Word Γ (fun i => (x i).j.answer
    (((x i).child (a i) (t i).rep (k i)).run (x i).j.g))) :
    Word Γ (fun i => (x i).j.answer (((x i).trial (a i) (t i).rep (k i)).run (x i).j.g)) := by
  apply ((data x src).shift (u := fun i => (x i).target (t i).rep (k i))
    (c := fun i => ((x i).child (a i) (t i).rep (k i)).run (x i).j.g)
    (target x src (a := a) (b := b) (t := t) (k := k) ha hb ht hk) hz).congr
  intro i
  exact congrArg (x i).j.answer ((x i).trial_run _ _ _).symm

end GI.Enumeration.Table.Lower.TrialWords

/-!
# Data for the next control segment

The source table remains on the queue until all the replies have
arrived. On return we recompute the alignments, shift the successful
answers and merge them in transversal order.
-/

namespace GI.Enumeration.Table.Lower.Round

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine
open GI.RAM.Quartic.Aligned.Common GI.Tables GI.Tables.Fixed
open GI.Graph.FirstPlans.Frame.Layers.Enumeration.LowerOps (stream gather_word)
open GI.RAM.First.Quartic.LowerOps (flat grid)

variable {r : Rates}

section

variable (a : Round r) (H : Header r)

def waiting := Control.middle (GI.Quartic.Table.Lower.Segments.state (a.input H) (a.items H) [])
def returned := Driver.frame (a.input H) ++ replies a.j a.raw
def continueAt := a.j.input H a.U a.xs a.z.p.action a.parents

def pending (b e : a.Parent) :=
  (List.finRange a.z.reps.length).flatMap (fun i => GI.Quartic.Table.Lower.Segments.item (a.slot H b e i))

theorem items_eq : (a.items H).flatMap GI.Quartic.Table.Lower.Segments.item =
    (List.finRange a.z.p.count).flatMap fun b =>
      (List.finRange a.z.p.count).flatMap (a.pending H b) := by
  simp only [items, Layer.pairs, List.product, List.flatMap_assoc, List.flatMap_map]
  rfl

theorem parent_none (b e : a.Parent) (ht : a.align b e = none) :
    a.parents b e = none := by
  unfold align at ht
  rw [parent_entry, cell, OrbitLayer.align, Query.run, ht]
  rfl

theorem parent_some (b e : a.Parent) (t : GeneratorCoset a.j.x.acting)
    (ht : a.align b e = some t) :
    a.parents b e = (a.pair b t.rep).run a.j.g := by
  unfold align at ht
  rw [parent_entry, cell, OrbitLayer.align, Query.run, ht]

end

variable {α : Type} {Γ : Context α} {H : Header r} (x : α → Round r)
    (src : Word Γ (fun i => (x i).input H))
    {a b : ∀ i, (x i).Parent}
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    {t : ∀ i, GeneratorCoset (x i).j.x.acting}
    (ht : ∀ i, (x i).align (a i) (b i) = some (t i))

include src ha hb ht

theorem slot_some {k : ∀ i, (x i).Index} (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => GI.Quartic.Table.Lower.Segments.item ((x i).slot H (a i) (b i) (k i))) := by
  have w := TrialWords.trial x src (a := a) (b := b) (t := t) (k := k) ha hb ht hk
  have v := (TrialWords.parsed x src).conjPrefix
    (fun i => (x i).chief) (fun i => (x i).small)
  refine ((Word.bit Γ true).append ((Word.bit Γ true).append
    ((Fields.frame_word w).append (Fields.frame_word v)))).congr ?_
  intro i
  rw [slot, ht i]
  rfl

variable (ys : Word Γ (fun i => replies (x i).j (x i).raw))
include ys

theorem shifted {k : ∀ i, (x i).Index} (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (x i).j.answer (((x i).trial (a i) (t i).rep (k i)).run (x i).j.g)) := by
  have d := TrialWords.data x src
  have y := reply_word (fun i => (x i).j) (fun i => (x i).raw)
    (a := a) (b := b) (k := k) d.size d.parents d.count ha hb hk ys
  apply TrialWords.shift x src (a := a) (b := b) (t := t) (k := k) ha hb ht hk
  exact y.congr (fun i => by rw [raw, ht i])

theorem shifted_stream :
    Word Γ (fun i => stream (x i).j ((x i).trial (a i) (t i).rep)) := by
  let n := fun i => (x i).z.reps.length
  have d := TrialWords.data x src
  apply flat (n := n) d.count (fun i l =>
    (x i).j.answer (((x i).trial (a i) (t i).rep l).run (x i).j.g))
  exact shifted (H := H) (Γ := Γ.bindFin n) (fun i => x i.1) (src.liftFin n)
    (a := fun i => a i.1) (b := fun i => b i.1) (t := fun i => t i.1) (k := fun i => i.2)
    (ha.liftFin n) (hb.liftFin n) (fun i => ht i.1) (ys.liftFin n) (Num.finIndex Γ n)

theorem recovered : Word Γ (fun i => (x i).j.answer ((x i).parents (a i) (b i))) := by
  have d := TrialWords.data x src
  have hw := shifted_stream x src (a := a) (b := b) (t := t) ha hb ht ys
  have out := gather_word (m := fun i => (x i).z.reps.length) (fun i => (x i).j)
    (fun i => (x i).trial (a i) (t i).rep) d.size d.count hw
  exact out.congr fun i => congrArg (x i).j.answer ((x i).parent_some _ _ _ (ht i)).symm

end GI.Enumeration.Table.Lower.Round

/-!
# Branching on a projected transporter

A failure returns a fixed payload. A success exposes the original
representative through the equality witnessing the branch. The
caller may keep an additional input word for the reply pass.
-/

namespace GI.Enumeration.Table.Lower.TrialWords

open GI.RAM GI.RAM.Formula

variable {r : Tables.Rates} {H : Header r} {α : Type} {Γ : Context α}

theorem branch (x : α → Round r) (src : Word Γ (fun i => (x i).input H))
    {a b : ∀ i, (x i).Parent} (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val)) {f y : α → Bits} {v : Bits} (hy : Word Γ y)
    (zero : ∀ i, (x i).align (a i) (b i) = none → f i = v)
    (ok : ∀ {β : Type} {Δ : Context β} (u : β → α)
      (t : ∀ l, GeneratorCoset (x (u l)).j.x.acting),
      Word Δ (fun l => (x (u l)).input H) →
      Num Δ (fun l => (a (u l)).val) → Num Δ (fun l => (b (u l)).val) →
      Word Δ (fun l => y (u l)) →
      (∀ l, (x (u l)).align (a (u l)) (b (u l)) = some (t l)) →
      Word Δ (fun l => f (u l))) :
    Word Γ f := by
  let q := fun i => (x i).align (a i) (b i)
  let good := fun i => (q i).isSome = true
  have visible := align x src (a := a) (b := b) ha hb
  have hg : Num Γ (fun i => First.Image.bit (good i)) := by
    apply (visible.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
    intro i
    unfold good q
    cases (x i).align (a i) (b i) with
    | none => exact (First.Image.bit_false (by simp)).symm
    | some t => exact (First.Image.bit_true rfl).symm
  apply First.Image.cases_word hg
  · let u := @Subtype.val α good
    let t := fun l : Subtype good => (q l.val).get l.property
    exact ok u t (src.reindex u) (ha.reindex u) (hb.reindex u) (hy.reindex u)
      (fun l => (Option.some_get l.property).symm)
  · apply (Word.const _ v).congr
    intro l
    apply (zero l.val _).symm
    exact Option.not_isSome_iff_eq_none.mp l.property

end GI.Enumeration.Table.Lower.TrialWords
