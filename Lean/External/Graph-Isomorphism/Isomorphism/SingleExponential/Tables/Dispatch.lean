module

public import Isomorphism.SingleExponential.Tables.Matrix

@[expose] public section

/-!
# A short block in a visible hierarchy

The actual degree bound controls the branch. The larger degree of the
numbered group is used only to type its physical wreath question.
-/

noncomputable section

namespace GI.Quartic.TableRAM.SingleExponential

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

section

open GI.RAM.First GI.RAM.First.Blocks GI.RAM.First.Blocks.Greedy

namespace Target

variable {x : Instance} (z : Target x)

theorem failure (h : z.focus.q ≤ x.d) (e : z.focus.permutation = none) :
    z.job = .charge z.price (.done none) := by
  rw [z.dispatch_eq,dispatch,Row.Enumeration.dispatch,dite_eq_left h,Layer.align]
  split
  · rfl
  · rename_i m hm
    exact (Option.some_ne_none _ (hm.symm.trans e)).elim

theorem success (h : z.focus.q ≤ x.d) (π : Perm z.focus.q)
    (e : z.focus.permutation = some π) :
    z.job = .charge z.price (z.focus.send (h.trans x.hk) (z.focus.grid.success e)) := by
  rw [z.dispatch_eq,dispatch,Row.Enumeration.dispatch,dite_eq_left h,Layer.align]
  split
  · rename_i hn
    exact (Option.some_ne_none _ (e.symm.trans hn)).elim
  · rename_i m hm
    have eq : m = π := Option.some.inj (hm.symm.trans e)
    subst π
    rfl

end Target

namespace Given

variable {α : Type} {Γ : Context α} {x : α → Instance} {z : ∀ i, Target (x i)}

theorem matched (h : Given Γ x z) : Word Γ (fun i => (z i).focus.matched) := by
  let v := fun i => (z i).focus.instanceData
  have w : Word Γ (fun i => (v i).wire) := h.raw
  have front := leading_word w
  have body := body_word w
  have t := walk_word w
  apply (t.iteTop ((Word.bit Γ true).append
    (front.append ((current_word t).append body))) (Word.bit _ false)).congr
  intro i
  exact (emitReply_eq (v i)).trans (congrArg (Greedy.reply (v i)) (z i).focus.foundMatching)

theorem missing (h : Given Γ x z) : Num Γ (fun i => Image.bit ((z i).focus.permutation = none)) :=
  emptyBit (z := fun i => (z i).focus.permutation) (fun i => Greedy.reply (z i).focus.instanceData)
    h.matched (fun _ => rfl) (fun _ _ => rfl)

theorem send (data : Given Γ x z) (h : ∀ i, (z i).focus.q ≤ (x i).d)
    (π : ∀ i, Perm (z i).focus.q) (e : ∀ i, (z i).focus.permutation = some (π i))
    (live : Ready Γ (fun i => (x i).session) (fun i =>
      (z i).focus.send ((h i).trans (x i).hk) ((z i).focus.grid.success (e i)))) :
    Executes Γ (fun i => (x i).session) (fun i =>
      (z i).focus.send ((h i).trans (x i).hk) ((z i).focus.grid.success (e i))) := by
  let a := fun i => (z i).focus.grid.success (e i)
  let hd := fun i => (h i).trans (x i).hk
  have word : Word Γ (fun i => ((z i).focus.filled (a i)).encode) := by
    apply (data.matched.drop (Num.const Γ 1)).congr
    intro i
    rw [(z i).focus.witness (π i) (e i)]
    rfl
  let r := fun i => (z i).focus.wreath (hd i) (a i)
  let w := fun i => (z i).focus.request (hd i) (a i)
  have view := Blocks.readable word
  have pack := wreathPacket (fun i => (x i).R) r live.degree data.arity live.gens
    ((Blocks.left_word view).congr (fun i => (z i).focus.left (a i)))
    ((Blocks.right_word view).congr (fun i => (z i).focus.right (a i)))
  have call := live.port (Δ := Γ) id id (fun _ _ => rfl) w (fun _ => List.mem_cons_self ..) pack
  have done := Plays.finish call
    (v := fun i => (x i).session.result ((z i).focus.send (hd i) (a i))) (by
      intro β f ans
      exact wreathRecover (fun i => (x (f i)).R) (fun i => r (f i))
        (live.degree.reindex f) (data.arity.reindex f)
        (fun i => (x (f i)).f (w (f i))) ans)
  exact Plays.congr done (fun i => ((z i).focus.one _ _).symm) (fun _ => rfl)

theorem short (data : Given Γ x z) (h : ∀ i, (z i).focus.q ≤ (x i).d)
    (live : Ready Γ (fun i => (x i).session) (fun i => (z i).job)) :
    Executes Γ (fun i => (x i).session) (fun i => (z i).job) := by
  apply Plays.option (z := fun i => (z i).focus.permutation) data.missing
  · intro β e miss
    apply Plays.congr (Plays.done (Word.bit (Γ.reindex e) false))
    · intro i
      dsimp only
      rw [(z (e i)).failure (h (e i)) (miss i)]
      rfl
    · intro i
      dsimp only
      rw [(z (e i)).failure (h (e i)) (miss i)]
      rfl
  intro β e π found
  let a := fun i => (z (e i)).focus.grid.success (found i)
  have eq := fun i => (z (e i)).success (h (e i)) (π i) (found i)
  have port := (live.reindex e).restrict (fun i => (x (e i)).session.used
    ((z (e i)).focus.send ((h (e i)).trans (x (e i)).hk) (a i))) (by
      intro i w hw
      dsimp only
      rw [eq i]
      exact hw)
  have call := (data.reindex e).send (fun i => h (e i)) π found port
  apply Plays.congr call
  · intro i
    dsimp only
    rw [eq i]
    rfl
  · intro i
    dsimp only
    rw [eq i]
    rfl

end Given

end

/-!
## Executing the enumerated image

A single successful scan suffices to supply all trial operands.
They are consumed in the order of the paired columns, with a separate
right-associated conjunction for each alternative.
-/

section

open GI.RAM.First

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Instance}
variable {z : ∀ i, Target (x i)}

theorem Given.listed (data : Given Γ x z) (l : ∀ i, (z i).focus.Lifts)
    (lifts : Scan.Batch Γ (fun i => (z i).focus.columns (l i)))
    (live : Ready Γ (fun i => (x i).session) (fun i => (z i).focus.listed (x i).pos (l i))) :
    Executes Γ (fun i => (x i).session) (fun i => (z i).focus.listed (x i).pos (l i)) := by
  have count : Num Γ (fun i => (l i).length) := lifts.count.congr (fun _ => List.length_map _)
  have pack : Word Γ (fun i => (z i).focus.pack (l i)) := Word.append lifts data.raw
  apply alternatives (x := fun i => (x i).session) (fun i => (z i).focus.trial (x i).pos) l live count
  intro β Δ e inc j hj trial current
  let c := fun i => (z (e i)).focus.inputs (l (e i)) (j i)
  have len : Num Δ (fun i => (c i).length) :=
    (data.arity.weaken inc).congr (fun i => ((z (e i)).focus.inputs_length (l (e i)) (j i)).symm)
  apply conjunction (x := fun i => (x (e i)).session) (fun i => (x (e i)).pos) c current len
  intro γ Θ f ext u hu
  have hs := (data.size.weaken inc).weaken ext
  have hq := (data.arity.weaken inc).weaken ext
  have hp := (pack.weaken inc).weaken ext
  exact (First.Listed.Pack.read_word hs hq hp (hj.weaken ext) hu).congr
    (fun i => (z (e (f i))).focus.operand (l (e (f i))) (j (f i)) (u i))

theorem Given.enumerated (data : Given Γ x z) (h : ∀ i, (x i).d < (z i).focus.q)
    (l : ∀ i, (z i).focus.Lifts) (e : ∀ i, (z i).scan = some (l i))
    (live : Ready Γ (fun i => (x i).session) (fun i => (z i).job)) :
    Executes Γ (fun i => (x i).session) (fun i => (z i).job) := by
  have eq := fun i => (z i).listed_eq (h i) (l i) (e i)
  have port := live.restrict
    (fun i => (x i).session.used ((z i).focus.listed (x i).pos (l i))) (by
      intro i w hw
      dsimp only
      rw [eq i]
      exact hw)
  have call := data.listed l (data.lifts l e) port
  apply Plays.congr call
  · intro i
    dsimp only
    rw [eq i]
    rfl
  · intro i
    dsimp only
    rw [eq i]
    rfl

end

/-!
## The primitive call on a strict overflow

The failing scan fixes the exact residual problem. Its acting group
is the child stabilizer. Its presentation is nested inside the root,
so the returned matrix result must first be restored by the original
translator.
-/

section

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

structure PrimitiveCase where
  x : Instance
  z : Target x
  large : x.d < z.focus.q
  failed : z.scan = none

namespace PrimitiveCase

variable (c : PrimitiveCase)

abbrev focus := c.z.focus
abbrev root := Row.root c.x.R
abbrev aligned := Row.aligned c.focus.p c.z.a c.focus.c c.focus.u
abbrev fixed := c.aligned.scope c.root
abbrev scope := c.aligned.nested c.root
abbrev base := c.scope.base
abbrev place : Place := ⟨c.x.session,c.x.pos,c.aligned.acting,c.scope⟩
abbrev cell := c.aligned.restricted c.root

abbrev block := Row.Enumeration.block c.x.R c.x.t c.focus.p c.z.a c.z.t.board.bounded
  (c.z.t.board.primitive c.z.large c.z.a) c.x.hg c.z.t.fixed c.large c.failed

abbrev solve : c.place.Cmd :=
  Row.Enumeration.primitive (a := Row.Enumeration.familyExponent) (Row.seed 0) c.x.hd c.x.main.aut c.scope c.x.t c.x.hk c.block c.cell

abbrev restore := c.aligned.restore c.root

theorem job : c.z.job = .charge c.z.price (c.solve.bind fun y => .done (c.restore y)) := by
  rw [c.z.dispatch_eq,Target.dispatch,Row.Enumeration.dispatch,dite_eq_right (Nat.not_le_of_lt c.large)]
  split
  · rename_i m hm
    exact (Option.some_ne_none _ (hm.symm.trans c.failed)).elim
  · rfl

theorem requested : c.z.job.requests c.x.f = c.solve.requests c.x.f := by
  rw [c.job,Query.requests,Query.requests_bind,Query.requests,List.append_nil]

theorem answer : c.z.job.run c.x.f = c.restore (c.solve.run c.x.f) := by
  rw [c.job,Query.run,Query.run_bind,Query.run]

theorem restore_eq (y : Answer c.aligned.acting) :
    (c.restore y).map (GeneratorCoset.project c.x.R.action) =
      Fixed.shift c.focus.raw.shift (y.map (GeneratorCoset.project c.base.action)) := by
  rw [restore,Aligned.restore,Fixed.shift_project]
  exact congrArg (Fixed.shift c.focus.raw.shift) (c.fixed.send_project y)

end PrimitiveCase

variable {α : Type} {Γ : Context α} {c : α → PrimitiveCase}

theorem restore (h : Given Γ (fun i => (c i).x) (fun i => (c i).z))
    (y : ∀ i, Answer (c i).aligned.acting)
    (v : Word Γ (fun i => (c i).place.wire (y i))) :
    Word Γ (fun i => (c i).x.session.reply ((c i).restore (y i))) := by
  have raw : Word Γ (fun i => (c i).focus.raw.encode ++ []) :=
    h.raw.congr (fun _ => (List.append_nil _).symm)
  have t := Adjusted.transporter_word raw
  apply (Adjusted.shift_word false h.size t v).congr
  intro i
  change Adjusted.shift false _ _ (Meet.tag ((y i).map (GeneratorCoset.project
    (c i).base.action))) = Meet.tag _
  rw [Adjusted.shift_eq,(c i).restore_eq]
  rfl

end

/-!
## Reducing the full table to the single primitive service

For long blocks the deterministic scan supplies either the complete list or a proof
of strict overflow. Only the latter branch enters the primitive
service. Both branches preserve the exact ordered parent dialogue.
-/

section

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

abbrev Known {α : Type} (Γ : Context α) (c : α → PrimitiveCase) :=
  Given Γ (fun i => (c i).x) (fun i => (c i).z)

abbrev Live {α : Type} (Γ : Context α) (c : α → PrimitiveCase) :=
  Available Γ (fun i => (c i).x.session) (fun i => (c i).x.session.used (c i).solve)

def Large : Prop :=
  ∀ {α : Type} {Γ : Context α} (c : α → PrimitiveCase), Known Γ c → Live Γ c →
    RunsAt Γ (fun i => (c i).place) (fun i => (c i).solve)

namespace Large

variable (run : Large)
include run

theorem expand {α : Type} {Γ : Context α} (c : α → PrimitiveCase) (known : Known Γ c)
    (live : Ready Γ (fun i => (c i).x.session) (fun i => (c i).z.job)) :
    Executes Γ (fun i => (c i).x.session) (fun i => (c i).z.job) := by
  have sub : Live Γ c := live.restrict _ (by
    intro i w hw
    change w ∈ (c i).z.job.requests (c i).x.f
    rw [(c i).requested]
    exact hw)
  have sent := run c known sub
  let y := fun i => (c i).solve.run (c i).x.f
  have done := Plays.finish sent
    (v := fun i => (c i).x.session.reply ((c i).restore (y i))) (by
      intro β e out
      exact restore (c := fun i => c (e i)) (known.reindex e) (fun i => y (e i)) out)
  apply Plays.congr done
  · exact fun i => congrArg (List.flatMap (c i).x.script) (c i).requested.symm
  · exact fun i => congrArg (c i).x.session.reply (c i).answer.symm

theorem pairs : Pairs := by
  intro α Γ x z data live
  apply Plays.ifTest (Fold.isLess data.degree data.arity)
  · intro β f long
    have info := data.reindex f
    apply Plays.option (z := fun i => (z (f i)).scan) info.overflow
    · intro γ e miss
      exact run.expand (fun i => ⟨x (f (e i)),z (f (e i)),long (e i),miss i⟩)
        (info.reindex e) ((live.reindex f).reindex e)
    intro γ e l hit
    exact (info.reindex e).enumerated (fun i => long (e i)) l hit ((live.reindex f).reindex e)
  intro β e small
  exact (data.reindex e).short (fun i => Nat.le_of_not_gt (small i)) (live.reindex e)

theorem computes : Computes := Stages.computes (Pairs.stages (pairs run))

end Large

end

end GI.Quartic.TableRAM.SingleExponential
