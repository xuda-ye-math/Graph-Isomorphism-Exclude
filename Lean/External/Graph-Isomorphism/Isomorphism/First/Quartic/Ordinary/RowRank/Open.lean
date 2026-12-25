module

public import Isomorphism.First.Quartic.Ordinary.RowRank.Spin

@[expose] public section

/-!
# Initializing the bounded iteration

The initial trial has the equality relation as its full solution set,
so a nonempty reply always passes the inclusion test. Its normalization
is computed from the generator word. An empty reply starts in a
terminal state.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment
open GI.RAM.Quartic.Aligned.Common

namespace Case

variable {r : Tables.Rates} (x : Case r)

abbrev initialValue := x.port.output x.seed

abbrev start : x.Progress :=
  match x.A.accept x.B x.u x.initialValue with
  | none => .inl none
  | some z => .inr z

theorem empty_start (e : x.initialValue = none) :
    [false,false] = x.wire.tagged x.start := by
  rw [start,e]
  rfl

theorem opened (ht : x.port.T.Correct) (hp : x.port.T.Priced)
    (good : ∀ q : x.port.Task, q.val.Good (x.port.f q))
    (z : GeneratorCoset (x.A.Product x.B)) (e : x.initialValue = some z) :
    [true] ++ x.layout.normalized [] z = x.wire.tagged x.start := by
  have valid : values x.initialValue = x.A.equality x.B x.u :=
    x.initial.solve_exact x.ord x.scope x.budget x.port.T x.port.f
      (x.R.initial_exact x.ord x.A x.B x.u) ht hp (fun q _ => good q)
  rw [e] at valid
  have hz : z.solutions ⊆ x.A.equality x.B x.u := valid.subset
  rw [start,e,x.A.accept_some x.B x.u z hz]
  erw [x.layout.normalized_eq [] z x.u hz]
  rfl

theorem extract (z : GeneratorCoset (x.A.Product x.B)) (e : x.initialValue = some z) :
    (QuarticJoined.reply x.target x.initialValue).drop 1 = x.layout.cosetWord z := by
  rw [e]
  rfl

end Case

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} {x : α → Case r}
    (ports : Ports Γ (fun i => (x i).port) T)
    (h : Rows.Measured Γ (fun i => (x i).row))
include ports h

omit h ports in
theorem initial_flag
    (w : Word Γ (fun i => QuarticJoined.reply (x i).target (x i).initialValue)) :
    Num Γ (fun i => bit ((x i).initialValue = none)) :=
  Solvable.absent (fun i => (x i).target.action) (fun i => (x i).initialValue) w

omit h ports in
theorem read_present
    (w : Word Γ (fun i => QuarticJoined.reply (x i).target (x i).initialValue))
    (z : ∀ i, GeneratorCoset ((x i).A.Product (x i).B))
    (eq : ∀ i, (x i).initialValue = some (z i)) :
    Word Γ (fun i => (x i).layout.cosetWord (z i)) :=
  (w.drop (Num.const Γ 1)).congr (fun i => (x i).extract (z i) (eq i))

omit h ports in
theorem copy_normal {D : α → QuarticJoined.Layout}
    (d : QuarticJoined.Layout.Display Γ D (fun _ => []))
    (z : ∀ i, (D i).Coset)
    (w : Word Γ (fun i => (D i).cosetWord (z i))) :
    Word Γ (fun i => [true] ++ (D i).normalized [] (z i)) :=
  (Word.const Γ [true]).append (d.normalize (z := z) w)

theorem open_present
    (w : Word Γ (fun i => QuarticJoined.reply (x i).target (x i).initialValue))
    (z : ∀ i, GeneratorCoset ((x i).A.Product (x i).B))
    (eq : ∀ i, (x i).initialValue = some (z i)) :
    Word Γ (fun i => (x i).wire.tagged (x i).start) := by
  apply (copy_normal (layout (x := x) h) (fun i => z i) (read_present (x := x) w z eq)).congr
  intro i
  exact (x i).opened (ports.correct i) (ports.priced i) (ports.good i) (z i) (eq i)

set_option maxHeartbeats 800000 in
theorem open_word
    (w : Word Γ (fun i => QuarticJoined.reply (x i).target (x i).initialValue)) :
    Word Γ (fun i => (x i).wire.tagged (x i).start) := by
  apply cases_word (initial_flag (x := x) w)
  · exact (Word.const _ [false,false]).congr fun i => (x i.val).empty_start i.property
  let e := @Subtype.val α (fun i => ¬(x i).initialValue = none)
  let z := fun i : {i // ¬(x i).initialValue = none} =>
    (x i.val).initialValue.get (Option.ne_none_iff_isSome.mp i.property)
  have eq (i : {i // ¬(x i).initialValue = none}) :
      (x (e i)).initialValue = some (z i) := (Option.some_get _).symm
  exact open_present (x := fun i => x (e i)) (ports.reindex e) (h.reindex e) (w.reindex e) z eq

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

