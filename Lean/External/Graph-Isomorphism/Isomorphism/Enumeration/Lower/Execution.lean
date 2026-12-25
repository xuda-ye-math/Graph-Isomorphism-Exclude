module

public import Isomorphism.Enumeration.Lower.Tasks
public import Isomorphism.Enumeration.Lower.Operations
public import GIMachine.First.Quartic.Segments.Load

@[expose] public section

/-!
# Compiling the two ordinary programs for a chief stage

The outward program writes all the jobs in row-major order.
The return program reads their replies and produces the tagged
parent packet. Both are compiled from single-input formulas.
-/

noncomputable section

namespace GI.Enumeration.Table.Lower.Round

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine
open GI.RAM.Quartic.Aligned.Common GI.Tables
open GI.RAM.First.Quartic.LowerOps (flat grid)

variable {r : Rates} {H : Header r} {α : Type} {Γ : Context α}
    (x : α → Round r) (src : Word Γ (fun i => (x i).input H))

section

variable {a b : ∀ i, (x i).Parent}
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))

include src ha hb

theorem slot_word {k : ∀ i, (x i).Index} (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => GI.Quartic.Table.Lower.Segments.item ((x i).slot H (a i) (b i) (k i))) := by
  refine TrialWords.branch x src (a := a) (b := b) (v := [true,false])
    (y := fun i => ones (k i).val) ha hb hk ?_ ?_
  · intro i h
    rw [slot, h]
    rfl
  intro β Δ u t w h₁ h₂ h₃ h
  exact slot_some (fun l => x (u l)) w (a := fun l => a (u l)) (b := fun l => b (u l))
    (t := t) (k := fun l => k (u l)) h₁ h₂ h h₃

theorem pending_word : Word Γ (fun i => (x i).pending H (a i) (b i)) := by
  let n := fun i => (x i).z.reps.length
  exact flat (TrialWords.data x src).count
    (fun i l => GI.Quartic.Table.Lower.Segments.item ((x i).slot H (a i) (b i) l))
    (slot_word (H := H) (Γ := Γ.bindFin n) (fun i => x i.1) (src.liftFin n)
      (a := fun i => a i.1) (b := fun i => b i.1) (k := fun i => i.2)
      (ha.liftFin n) (hb.liftFin n) (Num.finIndex Γ n))

theorem parent_word (ys : Word Γ (fun i => replies (x i).j (x i).raw)) :
    Word Γ (fun i => (x i).j.answer ((x i).parents (a i) (b i))) := by
  refine TrialWords.branch x src (a := a) (b := b) (v := [false]) ha hb ys ?_ ?_
  · intro i h
    rw [parent_none _ _ _ h]
    rfl
  intro β Δ u t w h₁ h₂ h₃ h
  exact recovered (fun l => x (u l)) w (a := fun l => a (u l)) (b := fun l => b (u l))
    (t := t) h₁ h₂ h h₃

end

include src in
theorem items_word : Word Γ (fun i => ((x i).items H).flatMap GI.Quartic.Table.Lower.Segments.item) := by
  let m := fun i => (x i).z.p.count
  let n := fun i : Σ i, Fin (m i) => m i.1
  have hm := (TrialWords.data x src).parents
  have h := pending_word (H := H) (Γ := (Γ.bindFin m).bindFin n) (fun i => x i.1.1) ((src.liftFin m).liftFin n)
    (a := fun i => i.1.2) (b := fun i => i.2)
    ((Num.finIndex Γ m).liftFin n) (Num.finIndex (Γ.bindFin m) n)
  have row := flat (hm.liftFin m) (fun i => (x i.1).pending H i.2) h
  exact (flat hm (fun i b => (List.finRange (m i)).flatMap ((x i).pending H b)) row).congr
    fun i => ((x i).items_eq H).symm

include src in
theorem waiting_word : Word Γ (fun i => (x i).waiting H) :=
  tagged_word ((items_word x src).append ((Word.bit Γ false).append
    ((Fields.frame_word src).append (Word.const _ [])))) false true

theorem continue_word (hw : Word Γ (fun i => (x i).returned H)) :
    Word Γ (fun i => (x i).continueAt H) := by
  obtain ⟨src, ys⟩ := Fields.split (w := fun i => (x i).input H)
    (tail := fun i => replies (x i).j (x i).raw) hw
  let m := fun i => (x i).z.p.count
  let n := fun i : Σ i, Fin (m i) => m i.1
  have hm := (TrialWords.data x src).parents
  have h := parent_word (H := H) (Γ := (Γ.bindFin m).bindFin n) (fun i => x i.1.1) ((src.liftFin m).liftFin n)
    (a := fun i => i.1.2) (b := fun i => i.2)
    ((Num.finIndex Γ m).liftFin n) (Num.finIndex (Γ.bindFin m) n) ((ys.liftFin m).liftFin n)
  have g := grid hm (fun i b e => (x i).j.answer ((x i).parents b e)) h
  exact (TrialWords.parsed x src).parent (fun i => (x i).chief)
    (fun i => (x i).small) (fun i => (x i).parents) g

def start (H : Header r) : Level.Routine (fun a : Round r => a.input H) (fun a => a.waiting H) :=
  Level.compile (waiting_word id (H := H) (Restrict.input _))

def finish (H : Header r) :
    Level.Routine (fun a : Round r => a.returned H) (fun a => a.continueAt H) :=
  Level.compile (continue_word id (H := H) (Restrict.input _))

end GI.Enumeration.Table.Lower.Round

end

/-!
# A polynomial charge for the controller

The size of the queued jobs is bounded by the time spent generating
them, plus the length of the source. The replies are independently
bounded by compactness. These estimates cover both compiled routines
and the stack operations for every row and label.
-/

noncomputable section

namespace GI.Enumeration.Table.Lower.Round

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Tables

variable {r : Rates} (H : Header r) {deg k : ℕ} (I : ImposeBlock deg k r)

def capacity (m : ℕ) :=
  Case.budget H m + (start H).A * Case.budget H m ^ (start H).b

def response (m : ℕ) := (2 + capacity H m) * Case.budget H m

def allowance (m : ℕ) :=
  capacity H m + response H m + (finish H).A * response H m ^ (finish H).b

def payment (I : ImposeBlock deg k r) (m : ℕ) := I.A * m ^ I.b

def price (m : ℕ) :=
  capacity H m * payment I m + GI.Quartic.Table.Lower.Segments.overhead (allowance H m)

theorem price_poly : Poly (price H I) := by
  have u := Case.budget_poly H
  have v : Poly (capacity H) :=
    u.add ((Poly.const _).mul (First.Stage.power u _))
  have w : Poly (response H) := ((Poly.const 2).add v).mul u
  have y : Poly (allowance H) :=
    (v.add w).add ((Poly.const _).mul (First.Stage.power w _))
  have z : Poly (payment I) := (Poly.const _).mul (First.Stage.power Poly.input _)
  exact (v.mul z).add (GI.Quartic.Table.Lower.Segments.overhead_poly.comp y)

theorem price_bound :
    ∃ A b : ℕ, ∀ m, 1 ≤ m → price H I m ≤ A * m ^ b := by
  obtain ⟨a,b,h⟩ := price_poly H I
  refine ⟨a * 2 ^ b, b, fun m hm => (h m).trans ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem capacity_le (m : ℕ) : capacity H m ≤ allowance H m :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem budget_le (m : ℕ) : Case.budget H m ≤ allowance H m :=
  (Nat.le_add_right _ _).trans (capacity_le H m)

theorem response_le (m : ℕ) : response H m ≤ allowance H m :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

private theorem item_count {Q : Type} (ts : List (GI.Quartic.Table.Lower.Segments.Task Q)) :
    ts.length ≤ (ts.flatMap (GI.Quartic.Table.Lower.Segments.item ∘ GI.Quartic.Table.Lower.Segments.Task.item)).length := by
  induction ts with
  | nil => exact Nat.le_refl 0
  | cons t ts ih =>
    have hp : 1 ≤ (GI.Quartic.Table.Lower.Segments.item t.item).length := by
      cases t.item with
      | none => exact Nat.succ_pos _
      | some z => exact Nat.succ_pos _
    rw [List.length_cons, Nat.add_comm, List.flatMap_cons, List.length_append]
    exact Nat.add_le_add hp ih

variable (a : Round r)

theorem source_length : (a.input H).length + 1 ≤ Case.budget H a.j.M :=
  a.j.layer_length H a.B _ a.ρ a.c a.fits a.rows a.compact

theorem items_length (E F : ℕ) (bound : (a.waiting H).length ≤ capacity H a.j.M) :
    ((a.tasks H E F).flatMap (GI.Quartic.Table.Lower.Segments.item ∘ GI.Quartic.Table.Lower.Segments.Task.item)).length ≤ capacity H a.j.M := by
  change ((a.tasks H E F).flatMap (fun t => GI.Quartic.Table.Lower.Segments.item t.item)).length ≤ _
  rw [← List.flatMap_map GI.Quartic.Table.Lower.Segments.Task.item GI.Quartic.Table.Lower.Segments.item, tasks_items]
  simp only [waiting, Affine.Control.middle, Affine.Control.tag, GI.Quartic.Table.Lower.Segments.state,
    List.length_cons, List.length_append] at bound
  omega

theorem count_le (E F : ℕ) (bound : (a.waiting H).length ≤ capacity H a.j.M) :
    (a.tasks H E F).length ≤ capacity H a.j.M :=
  (item_count _).trans (a.items_length H E F bound)

theorem replies_length (E F : ℕ) (bound : (a.waiting H).length ≤ capacity H a.j.M) :
    ((a.tasks H E F).flatMap GI.Quartic.Table.Lower.Segments.Task.reply).length ≤
      capacity H a.j.M * Case.budget H a.j.M :=
  (a.tasks_reply_length H E F).trans (Nat.mul_le_mul_right _ (a.count_le H E F bound))

theorem returned_length (bound : (a.waiting H).length ≤ capacity H a.j.M) :
    (a.returned H).length + 1 ≤ response H a.j.M := by
  have hs := a.source_length H
  have hr := a.replies_length H 0 0 bound
  rw [tasks_reply] at hr
  rw [returned, List.length_append, Driver.frame_length, response, Nat.add_mul]
  omega

end GI.Enumeration.Table.Lower.Round

end

/-!
# Dispatch and return for one available job

The suspended continuation includes the unprocessed queue. Putting
it in front of the child's answer appends that answer to the replies
without recoding it or inspecting earlier returns.
-/

namespace GI.Enumeration.Table.Lower.Segments

open GI.Quartic.Table.Lower.Segments

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Affine GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

variable {deg k N : ℕ} {r : Rates} {j : Case r} {C : Control.Code} {s : State}
    {I : Block} {finish : Program} (hs : j.Ready deg s)
    (hn : C.next = codeNext deg I finish)

include hs in
theorem held_ready (x v : Bits) :
    let t := held deg s x v
    (localPort (deg+15)).prepared j.d t ∧
    t.reg (30+deg) = Orbits.bits j.w j.h j.hf ∧
    t.reg (42+deg) = (adjustInput j.x).reverse := by
  have hb : j.Ready deg (stored deg s x) := hs.bank _
  refine ⟨⟨fun i hi => ?_,?_⟩,?_,?_⟩
  · rw [held,State.set_other _ (show i ≠ slot deg by unfold slot; omega)]
    exact hb.1.1 i (by omega)
  · change (held deg s x v).reg 26 = _
    rw [held,State.set_other _ (show 26 ≠ slot deg by unfold slot; omega)]
    exact hb.1.2
  · rw [held,State.set_other _ (show 30+deg ≠ slot deg by unfold slot; omega)]
    exact hb.2.1
  rw [held,State.set_other _ (show 42+deg ≠ slot deg by unfold slot; omega)]
  exact hb.2.2

include hs hn in
theorem dispatch {u v z x y : Bits} {qs rs : List (Request j)} {p q : ℕ}
    (hu : u.length ≤ N) (hv : v.length ≤ N) (hx : x.length ≤ 4*N+2)
    (impose : ∀ t, (localPort (deg+15)).prepared j.d t →
      t.reg (30+deg) = Orbits.bits j.w j.h j.hf →
      t.reg (42+deg) = (adjustInput j.x).reverse →
      LocalRun (j.port k) I (t.set 0 u) (t.set 0 z) qs p)
    (child : ∀ t, j.Ready deg t →
      Control.Moves deg C (j.port k) (t.set 0 (v ++ z))
        (t.set 0 (Control.back y)) rs q) :
    Control.Moves deg C (j.port k)
      (s.set 0 (Control.middle (item (some (u,v)) ++ x)))
      (s.set 0 (Control.middle (x ++ y))) (qs ++ rs) (p+q+stepCost N) := by
  have h₁ := hs.1.1 1 (.inl (by decide))
  have h₂ := hs.1.1 2 (.inl (by decide))
  have he := hs.1.1 (slot deg) (.inr (by unfold slot; omega))
  have prep := load_run deg s h₁ h₂ he u v x
  have occupied := held_ready hs x v
  have run := impose (held deg s x v) occupied.1 occupied.2.1 occupied.2.2
  have back := release_run deg s h₂ he x v z
  have h := LocalRun.after prep (run.before back)
  let w := Driver.frame u ++ (Driver.frame v ++ x)
  have h' := Control.split_run (p := beginJob deg I) (q := .basic missing) true w h
  have h'' := Control.split_run (p := Control.split (beginJob deg I) (.basic missing))
    (q := .basic finish) true (true :: w) h'
  unfold codeNext at hn
  rw [← hn] at h''
  have first : Control.Moves deg C (j.port k) _ _ _ _ := Control.middle_run (deg := deg) (c := C) _ h''
  have recStep : Control.Moves deg C (j.port k) _ _ _ _ := child (stored deg s x) (hs.bank _)
  have last : Control.Moves deg C (j.port k) _ _ _ _ := Control.child (x := Control.middle x) (xs := s.reg (Control.stack deg))
    h₁ h₂ recStep
  rw [show Control.bank deg s (s.reg (Control.stack deg)) = s from State.set_id ..] at last
  have both : Control.Moves deg C (j.port k) _ _ _ _ := Segment.append first last
  rw [item,List.cons_append,List.cons_append,List.append_assoc]
  apply Segment.mono both
  simp only [loadCost,Control.middle,Control.tag,List.length_cons,stepCost]
  omega

end GI.Enumeration.Table.Lower.Segments

/-!
# The queue invariant

Replies are appended in order, including the failures. The remaining
encoded jobs and the accumulated replies never exceed their original
bounds. The fee of a recursive child enters the sum with coefficient
one, independently of the number of its siblings.
-/

namespace GI.Enumeration.Table.Lower.Segments

open GI.Quartic.Table.Lower.Segments

open GI.RAM GI.RAM.First.Affine GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

variable {deg k N : ℕ} {r : Rates} {j : Case r} {C : Control.Code} {s : State}
    {I : Block} {finish : Program} (hs : j.Ready deg s)
    (hn : C.next = codeNext deg I finish)

include hs hn in
theorem advance (a : GI.Quartic.Table.Lower.Segments.Task (Request j)) (hv : Valid deg k I j C N a)
    (hi : (item a.item).length ≤ N) (x : Bits) (hx : x.length ≤ 4*N+2) :
    Control.Moves deg C (j.port k) (s.set 0 (Control.middle (item a.item ++ x)))
      (s.set 0 (Control.middle (x ++ a.reply))) a.log (a.fee + stepCost N) := by
  cases h : a.item with
  | none =>
    rw [Valid,h] at hv
    obtain ⟨e,f⟩ := hv
    rw [e,f]
    have h₁ := hs.1.1 1 (.inl (by decide))
    have m := LocalRun.basic (P := j.port k) (missing_run s h₁ x)
    have b := Control.split_run (p := beginJob deg I) (q := .basic missing) false x m
    have c := Control.split_run (p := Control.split (beginJob deg I) (.basic missing))
      (q := .basic finish) true (false :: x) b
    unfold codeNext at hn
    rw [← hn] at c
    apply Segment.mono (Control.middle_run (deg := deg) (c := C) _ c)
    unfold stepCost
    omega
  | some uv =>
    obtain ⟨u,v⟩ := uv
    rw [Valid,h] at hv
    obtain ⟨z,qs,rs,p,q,e,hcost,_,imp,child⟩ := hv
    rw [h,item,List.length_cons,List.length_cons,List.length_append,
      Driver.frame_length,Driver.frame_length] at hi
    rw [e]
    exact Segment.mono (dispatch hs hn (by omega : u.length ≤ N)
      (by omega : v.length ≤ N) hx imp child) (Nat.add_le_add_right hcost _)

theorem state_cons (x : Bits) (a : Item) (l : List Item) (y : Bits) :
    state x (a :: l) y = item a ++ state x l y := by
  rw [state,List.flatMap_cons,List.append_assoc,state]

theorem state_append (x : Bits) (l : List Item) (y z : Bits) :
    state x l y ++ z = state x l (y ++ z) := by
  simp only [state,List.append_assoc,List.cons_append]

include hs hn in
theorem queue (l : List (GI.Quartic.Table.Lower.Segments.Task (Request j))) (hv : ∀ a ∈ l, Valid deg k I j C N a)
    {x : Bits} (hx : x.length ≤ N) (hi : (l.flatMap (item ∘ GI.Quartic.Table.Lower.Segments.Task.item)).length ≤ N)
    (y : Bits) (hy : y.length + (l.flatMap GI.Quartic.Table.Lower.Segments.Task.reply).length ≤ N) :
    Control.Moves deg C (j.port k)
      (s.set 0 (Control.middle (state x (l.map GI.Quartic.Table.Lower.Segments.Task.item) y)))
      (s.set 0 (Control.middle (state x [] (y ++ l.flatMap GI.Quartic.Table.Lower.Segments.Task.reply))))
      (l.flatMap GI.Quartic.Table.Lower.Segments.Task.log) ((l.map GI.Quartic.Table.Lower.Segments.Task.fee).sum + l.length * stepCost N) := by
  induction l generalizing y with
  | nil =>
    simp only [List.map_nil,List.flatMap_nil,List.append_nil,List.sum_nil,List.length_nil,
      Nat.zero_mul,Nat.zero_add]
    exact Segment.nil
  | cons a l ih =>
    rw [List.forall_mem_cons] at hv
    rw [List.flatMap_cons,List.length_append,Function.comp_apply] at hi
    rw [List.flatMap_cons,List.length_append] at hy
    have ht : (state x (l.map GI.Quartic.Table.Lower.Segments.Task.item) y).length ≤ 4*N+2 := by
      rw [state,List.length_append,List.flatMap_map,List.length_cons,List.length_append,
        Driver.frame_length]
      change (l.flatMap (item ∘ GI.Quartic.Table.Lower.Segments.Task.item)).length + (2*x.length+1+y.length+1) ≤ _
      omega
    have head : Control.Moves deg C (j.port k) _ _ _ _ := advance hs hn a hv.1 (by omega) _ ht
    rw [state_append] at head
    have rest : Control.Moves deg C (j.port k) _ _ _ _ := ih hv.2 (by omega) (y ++ a.reply) (by rw [List.length_append]; omega)
    have all : Control.Moves deg C (j.port k) _ _ _ _ := Segment.append head rest
    rw [List.append_assoc y] at all
    rw [List.map_cons,state_cons,List.flatMap_cons,List.flatMap_cons,List.map_cons,
      List.sum_cons,List.length_cons,Nat.succ_mul]
    apply Segment.mono all
    omega

end GI.Enumeration.Table.Lower.Segments

/-!
# The lower layer as one control segment

The initial program creates a queue. After the final reply the next
program sees just the original framed layer and the reply stream.
Every child log is included once and every child fee is charged once.
-/

namespace GI.Enumeration.Table.Lower.Segments

open GI.Quartic.Table.Lower.Segments

open GI.RAM GI.RAM.First.Affine GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

theorem run {deg k N : ℕ} {r : Rates} {j : Case r} {C : Control.Code} {s : State}
    {I : Block} {start finish : Program} {x w : Bits} (l : List (GI.Quartic.Table.Lower.Segments.Task (Request j)))
    (hs : j.Ready deg s) (h₀ : C.low = codeLow deg start)
    (h₁ : C.next = codeNext deg I finish) (hv : ∀ a ∈ l, Valid deg k I j C N a)
    (hx : x.length ≤ N) (hi : (l.flatMap (item ∘ GI.Quartic.Table.Lower.Segments.Task.item)).length ≤ N)
    (hy : (l.flatMap GI.Quartic.Table.Lower.Segments.Task.reply).length ≤ N) (hl : l.length ≤ N)
    (beginRun : RunsTo start (s.set 0 x)
      (s.set 0 (Control.middle (state x (l.map GI.Quartic.Table.Lower.Segments.Task.item) []))) N)
    (endRun : RunsTo finish (s.set 0 (Driver.frame x ++ l.flatMap GI.Quartic.Table.Lower.Segments.Task.reply)) (s.set 0 w) N) :
    Control.Moves deg C (j.port k) (s.set 0 (Control.lower x)) (s.set 0 w)
      (l.flatMap GI.Quartic.Table.Lower.Segments.Task.log) ((l.map GI.Quartic.Table.Lower.Segments.Task.fee).sum + overhead N) := by
  have init := LocalRun.basic (P := j.port k) beginRun
  unfold codeLow at h₀
  rw [← h₀] at init
  have first : Control.Moves deg C (j.port k) _ _ _ _ := Control.lower_run (deg := deg) (c := C) x init
  have loop : Control.Moves deg C (j.port k) _ _ _ _ := queue hs h₁ l hv hx hi [] (by simpa only [List.length_nil,Nat.zero_add] using hy)
  have tail := Control.split_run (P := j.port k)
    (p := Control.split (beginJob deg I) (.basic missing)) (q := .basic finish)
    false (Driver.frame x ++ l.flatMap GI.Quartic.Table.Lower.Segments.Task.reply) (LocalRun.basic endRun)
  unfold codeNext at h₁
  rw [← h₁] at tail
  have last : Control.Moves deg C (j.port k) _ _ _ _ := Control.middle_run (deg := deg) (c := C) _ tail
  have full : Control.Moves deg C (j.port k) _ _ _ _ := Segment.append first (Segment.append loop last)
  rw [List.nil_append,List.append_nil] at full
  apply Segment.mono full
  have h := Nat.mul_le_mul_right (stepCost N) hl
  unfold overhead
  omega

end GI.Enumeration.Table.Lower.Segments

/-!
# Running the queued sweep

Both compiled routines reuse the same empty bank. Register growth
during the first routine bounds the number and total size of the
jobs. The proof uses the same allowance at each recursive return.
-/

noncomputable section

namespace GI.Enumeration.Table.Lower.Round

open GI.RAM GI.RAM.First GI.RAM.First.Affine GI.RAM.First.Listed GI.Tables

variable {r : Rates} (H : Header r) {deg k : ℕ} (I : ImposeBlock deg k r)
    (a : Round r) {s : State} (hs : a.j.Ready deg s)

def low (deg : ℕ) := GI.Quartic.Table.Lower.Segments.codeLow deg ((start H).code (deg + 14))

def next := GI.Quartic.Table.Lower.Segments.codeNext deg I.code ((finish H).code (deg + 14))

include hs

private theorem execute {u v : Round r → Bits} (K : Level.Routine u v) :
    RunsTo (K.code (deg + 14)) (s.set 0 (u a)) (s.set 0 (v a)) (K.A * ((u a).length + 1)^K.b) := by
  have hh : high (deg + 14) (s.set 0 (u a)) := fun i hi => by
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1.1 i (.inr hi)
  have h := K.run _ a _ hh (State.set_here ..)
  rwa [State.set_set] at h

theorem begin_run : RunsTo ((start H).code (deg + 14)) (s.set 0 (a.input H))
    (s.set 0 (a.waiting H)) ((start H).A * Case.budget H a.j.M ^ (start H).b) :=
  (a.execute hs (start H)).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.source_length H) _))

theorem waiting_length : (a.waiting H).length ≤ capacity H a.j.M := by
  have h := Driver.register_length (a.begin_run H hs) 0
  rw [State.set_here, State.set_here] at h
  exact h.trans (Nat.add_le_add_right ((Nat.le_succ _).trans (a.source_length H)) _)

theorem start_run (E F : ℕ) : RunsTo ((start H).code (deg + 14)) (s.set 0 (a.input H))
    (s.set 0 (Control.middle (GI.Quartic.Table.Lower.Segments.state (a.input H)
      ((a.tasks H E F).map GI.Quartic.Table.Lower.Segments.Task.item) []))) (allowance H a.j.M) := by
  rw [tasks_items]
  exact (a.begin_run H hs).mono ((Nat.le_add_left _ _).trans (capacity_le H _))

theorem finish_run (E F : ℕ) : RunsTo ((finish H).code (deg + 14))
    (s.set 0 (Driver.frame (a.input H) ++ (a.tasks H E F).flatMap GI.Quartic.Table.Lower.Segments.Task.reply))
    (s.set 0 (a.continueAt H)) (allowance H a.j.M) := by
  rw [tasks_reply]
  have h := a.returned_length H (a.waiting_length H hs)
  exact (a.execute hs (finish H)).mono
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans (Nat.le_add_left _ _))

variable {C : Control.Code} {F : ℕ}

theorem scheduled (h₀ : C.low = low H deg) (h₁ : C.next = next H I)
    (tail : a.j.Executes deg k H C F a.U a.xs a.D) :
    Control.Moves deg C (a.j.port k) (s.set 0 (Control.lower (a.input H)))
      (s.set 0 (a.continueAt H)) (a.sweep.requests a.j.g)
      (price H I a.j.M + F * a.sweep.localCost a.j.g) := by
  let E := payment I a.j.M
  let N := allowance H a.j.M
  let l := a.tasks H E F
  have bound := a.waiting_length H hs
  have len := a.count_le H E F bound
  have charge : I.A * a.j.N ^ I.b ≤ E :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a.j.reserve_le _)
  have req : ((a.tasks H E F).flatMap GI.Quartic.Table.Lower.Segments.Task.reply).length ≤ N :=
    (a.replies_length H E F bound).trans
      ((Nat.mul_le_mul_right _ (Nat.le_add_left _ 2)).trans (response_le H _))
  have h : Control.Moves deg C (a.j.port k) (s.set 0 (Control.lower (a.input H)))
      (s.set 0 (a.continueAt H)) (l.flatMap GI.Quartic.Table.Lower.Segments.Task.log)
      ((l.map GI.Quartic.Table.Lower.Segments.Task.fee).sum + GI.Quartic.Table.Lower.Segments.overhead N) :=
    Segments.run l hs h₀ h₁ (a.tasks_valid H E F I (budget_le H _) charge tail)
      ((Nat.le_succ _).trans ((a.source_length H).trans (budget_le H _)))
      ((a.items_length H E F bound).trans (capacity_le H _)) req (len.trans (capacity_le H _))
      (a.start_run H hs E F) (a.finish_run H hs E F)
  have fee : (l.map GI.Quartic.Table.Lower.Segments.Task.fee).sum + GI.Quartic.Table.Lower.Segments.overhead N ≤
      price H I a.j.M + F * a.sweep.localCost a.j.g := by
    have h₁ := a.tasks_fee H E F
    have h₂ := Nat.mul_le_mul_right E len
    change _ ≤ capacity H a.j.M * E + GI.Quartic.Table.Lower.Segments.overhead N + _
    unfold l
    omega
  unfold l at h
  rw [tasks_log] at h
  intro _ _ _ cont
  exact Segment.mono h fee cont

end GI.Enumeration.Table.Lower.Round

end
