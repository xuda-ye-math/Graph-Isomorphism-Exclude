module

public import Isomorphism.First.Enumeration.Table.Interval

@[expose] public section

/-!
# Executing the lower traversal at the enumeration price

The queue and its stored continuations are exactly the ones of the
original radical machine. Each transfer uses only the computed profile
and the port restricted to the current instruction.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

open GI.RAM.First.Affine.Upper (skip_word skips)

variable {α β : Type} {Γ : Context α} {z : α → Ground r a}

theorem enumeration_initial_word (k : EnumerationReady Γ z) {b : ∀ i, RowPacket (z i)}
    (hp : Word Γ (fun i => (b i).packet)) :
    Word Γ (fun i => (b i).entry (Node.bot (z i).y.x) (Affine.chain (z i).y.tree)) := by
  have namesReady : Word Γ (fun i => names (z i) (Affine.chain (z i).y.tree)) :=
    (k.series.afterFields (Num.const Γ 1)).congr (fun _ => Restrict.after_one _ _)
  exact next_word (z := z) (B := fun i => Node.bot (z i).y.x)
    (xs := fun i => Affine.chain (z i).y.tree) namesReady
    ((Num.const Γ 0).put.append namesReady) hp

theorem enumeration_endpoint {B : ∀ i, Node (z i).y.x} {xs : ∀ i, Path (z i)}
    (k : EnumerationReady Γ z) (h : Word Γ (fun i => endpoints (z i) (B i) (xs i))) :
    PermList Γ (fun i => Affine.visible (B i)) ∧ Word Γ (fun i => names (z i) (xs i)) := by
  have rest : Word Γ (fun i => names (z i) (xs i)) :=
    (skip_word k.data.size h).congr (fun i => skips (z i).y.x.b _ _)
  exact ⟨(Restrict.before_word h rest).congr (fun _ => Restrict.before_append _ _),rest⟩

structure EnumerationParsed (Γ : Context α) {z : α → Ground r a} (u : ∀ i, Round (z i)) : Prop where
  visible : EnumerationStageView Γ (fun i => (u i).x)
  rest : Word Γ (fun i => (u i).rest)
  tail : Word Γ (fun i => names (z i) (u i).xs)

variable {u : ∀ i, Round (z i)}

theorem enumeration_parse (k : EnumerationReady Γ z) (h : Word Γ (fun i => (u i).packet)) :
    EnumerationParsed Γ u := by
  obtain ⟨hdr,hp⟩ := readPair h
  obtain ⟨lo,rest⟩ := enumeration_endpoint (B := fun i => (u i).B) (xs := fun i => (u i).path) k hdr
  have next : Word Γ (fun i => (u i).rest) := by
    apply rest.congr
    intro i
    unfold Round.rest Round.path endpoints names
    rw [List.flatMap_cons]
    rfl
  obtain ⟨hi,tail⟩ := enumeration_endpoint (B := fun i => (u i).U) (xs := fun i => (u i).xs) k next
  exact ⟨⟨EnumerationSeen.ofPacket (b := fun i => (u i).p.board) k hp,lo,hi⟩,next,tail⟩

theorem EnumerationParsed.reindex (h : EnumerationParsed Γ u) (e : β → α) :
    EnumerationParsed (Γ.reindex e) (fun i => u (e i)) :=
  ⟨h.visible.weaken ⟨id,fun _ _ => rfl⟩,h.rest.reindex e,h.tail.reindex e⟩

theorem EnumerationParsed.next (h : EnumerationParsed Γ u) {p : ∀ i, RowPacket (z i)}
    (hp : Word Γ (fun i => (p i).packet)) :
    Word Γ (fun i => (p i).entry (u i).U (u i).xs) :=
  next_word (z := z) (B := fun i => (u i).U) (xs := fun i => (u i).xs) h.tail h.rest hp

end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

open GI.RAM.First.Quartic.LowerOps (flat)
open GI.RAM.First.Labels (readNat)

variable {α : Type} {Γ : Context α} {m q : α → ℕ}

theorem enumeration_begin_queue {z : α → Ground r a} {u : ∀ i, Round (z i)}
    (k : EnumerationReady Γ z) (w : Word Γ (fun i => (u i).packet)) :
    Word Γ (fun i => (u i).waiting) := by
  have h := (enumeration_parse (u := u) k w).visible
  exact Labelled.Interpreter.queued w ((Word.bit Γ true).append (writePair w (Word.const _ [])))
    (Word.const _ []) (tickets_word h.m h.reps)

end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

def EnumerationRuns (E : Machine r a) : Prop :=
  ∀ {α : Type} {Γ : Context α} (z : α → Ground r a), EnumerationReady Γ z →
    ∀ (x : α → Bits) (j : α → Jump) (l : ∀ i, List (z i).wide.x.Request) (t : α → List Bits),
    (∀ i, E (z i) (x i) (j i) (l i)) → Port Γ z l →
    Word Γ x → Word Γ (fun i => Stack.saved (t i)) →
      Plays Γ (fun i => (l i).flatMap (z i).wide.x.script)
        (fun i => Stack.advance (j i) (t i))

variable {E : Machine r a}

theorem EnumerationRuns.effective (h : EnumerationRuns E) {α : Type} {Γ : Context α} {z : α → Ground r a}
    (k : EnumerationReady Γ z) {l : ∀ i, List (z i).wide.x.Request} (port : Port Γ z l) :
    Stack.Effective Γ (Q := fun i => (z i).wide.x.Request)
      (fun i => Stack.guard (fun q => q ∈ l i) (E (z i))) (fun i => (z i).wide.x.script) := by
  constructor
  intro β Δ e inc x j w t step
  exact h (z ∘ e) (k.weaken inc) x j w t (fun i => (step i).1)
    ((port.weaken inc).restrict (fun i q => q ∈ w i) (fun i => (step i).2))

universe v

variable {I : Ground r a → Type v}
    {source : ∀ z, I z → Bits} {move : ∀ z, I z → Jump}
    {log : ∀ z, I z → List z.wide.x.Request}

theorem enumeration_run_rule
    (h : ∀ {α : Type} {Γ : Context α} (z : α → Ground r a), EnumerationReady Γ z →
      ∀ (u : ∀ i, I (z i)) (t : α → List Bits), Port Γ z (fun i => log (z i) (u i)) →
      Word Γ (fun i => source (z i) (u i)) → Word Γ (fun i => Stack.saved (t i)) →
      Plays Γ (fun i => (log (z i) (u i)).flatMap (z i).wide.x.script)
        (fun i => Stack.advance (move (z i) (u i)) (t i))) :
    EnumerationRuns (rule source move log) := by
  intro α Γ z k x j l t step
  choose u hx hj hl using step
  rw [funext hx,funext hj,funext hl]
  exact h z k u t

end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

open Labelled.Interpreter (queued)

variable {E F : Machine r a}

theorem EnumerationRuns.choose (h : EnumerationRuns E) (g : EnumerationRuns F) :
    EnumerationRuns (fun p => branch (E p) (F p)) := by
  intro α Γ p k x a l t step port hx ht
  have test : Num Γ (fun i => bit ((x i).headD false = true)) := by
    apply (hx.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
    intro i
    split
    · exact (bit_true ‹_›).symm
    exact (bit_false ‹_›).symm
  have tail := hx.drop (Num.const _ 1)
  apply Plays.cases test
  · let e := @Subtype.val α (fun i => (x i).headD false = true)
    apply h (Γ := Γ.reindex e) (p ∘ e) (k.weaken ⟨id,fun _ _ => rfl⟩)
      (fun i => (x (e i)).drop 1) (a ∘ e) (fun i => l (e i)) (t ∘ e) _
      (port.reindex e) (tail.reindex e) (ht.reindex e)
    intro i
    have v := step (e i)
    have eq : (x (e i)).headD false = true := i.property
    cases he : x (e i) with
    | nil => rw [he] at eq; contradiction
    | cons b u =>
      rw [he] at v eq
      cases b
      · contradiction
      exact v
  · let e := @Subtype.val α (fun i => ¬(x i).headD false = true)
    apply g (Γ := Γ.reindex e) (p ∘ e) (k.weaken ⟨id,fun _ _ => rfl⟩)
      (fun i => (x (e i)).drop 1) (a ∘ e) (fun i => l (e i)) (t ∘ e) _
      (port.reindex e) (tail.reindex e) (ht.reindex e)
    intro i
    have v := step (e i)
    have eq : ¬(x (e i)).headD false = true := i.property
    cases he : x (e i) with
    | nil => rw [he] at v; exact False.elim v
    | cons b u =>
      rw [he] at v eq
      cases b
      · exact v
      exact False.elim (eq rfl)

theorem EnumerationRuns.finish (h : EnumerationRuns F) : EnumerationRuns (fun p => completed (F p)) := by
  intro α Γ p k x a l t step port hx ht
  choose s v r eq good using step
  obtain ⟨hs,hv⟩ := readPair (hx.congr eq)
  exact h p k _ a l t good port (writePair hs (readPair (readPair hv).2).1) ht

theorem enumeration_ready_waiting : EnumerationRuns (r := r) (a := a) (fun _ => waiting) := by
  intro α Γ p _ x a l t step _ hx ht
  choose s v u y r eq ja jl using step
  rw [funext ja,funext jl]
  obtain ⟨hs,hw⟩ := readPair (hx.congr eq)
  obtain ⟨hv,hw⟩ := readPair hw
  obtain ⟨hu,hw⟩ := readPair hw
  obtain ⟨hy,hr⟩ := readPair hw
  exact Plays.done (Stack.push_word (writePair hs (writePair hv (writePair hu hr)))
    ((Word.const _ [false,false]).append (hv.append hy)) ht)

theorem enumeration_ready_returning : EnumerationRuns (r := r) (a := a) (fun _ => returning) := by
  intro α Γ p _ x a l t step _ hx ht
  choose s v u r z eq ja jl using step
  rw [funext ja,funext jl]
  have full := ((Word.bit _ true).append (hx.congr eq)).congr (fun _ => stash_bit ..)
  obtain ⟨hc,hz⟩ := readPair full
  obtain ⟨hs,hw⟩ := readPair hc
  obtain ⟨hv,hw⟩ := readPair hw
  obtain ⟨hu,hr⟩ := readPair hw
  exact Plays.done (Stack.begin_word (queued hs hv
    (hu.append (First.Listed.Pack.frame_word hz)) hr) ht)

theorem EnumerationRuns.scan (h : EnumerationRuns E) (g : EnumerationRuns F) :
    EnumerationRuns (fun p => scanner (E p) (F p)) :=
  by
    unfold scanner
    apply EnumerationRuns.choose
    · exact @enumeration_ready_returning r a
    apply EnumerationRuns.choose
    · apply EnumerationRuns.choose
      · exact @enumeration_ready_waiting r a
      apply EnumerationRuns.finish
      exact @g
    exact @h

end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

theorem enumeration_run_high (aut : Family a) : EnumerationRuns (r := r) high (a := a) := by
  apply enumeration_run_rule
  intro α Γ z k v t port hp ht
  have h := EnumerationSeen.ofPacket (b := fun i => (v i).p.board) k hp
  exact Stack.returned (h.upper aut (fun i => (v i).hb) port) ht

theorem enumeration_run_low : EnumerationRuns (r := r) (a := a) low := by
  apply enumeration_run_rule
  intro α Γ z k u t _ hp ht
  exact Plays.done (Stack.begin_word (enumeration_begin_queue (u := u) k hp) ht)

theorem enumeration_run_complete : EnumerationRuns (r := r) (a := a) complete := by
  apply enumeration_run_rule
  intro α Γ z k v t _ hw ht
  obtain ⟨hp,hy⟩ := readPair hw
  have h := enumeration_parse (u := fun i => (v i).u) k hp
  have next := h.visible.parent (fun i => (v i).D) hy
  exact Plays.done (Stack.begin_word
    (h.next (p := fun i => (v i).u.parent (v i).D) next) ht)

end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

variable {α : Type} {Γ : Context α} {z : α → Ground r a}

theorem enumeration_trial_hit {v : ∀ i, Trial (z i)} {t : α → List Bits}
    (h : EnumerationParsed Γ (fun i => (v i).u))
    (hb : Num Γ (fun i => (v i).b.val)) (he : Num Γ (fun i => (v i).e.val))
    (hj : Num Γ (fun i => (v i).k.val))
    (port : Port Γ z (fun i => (v i).log))
    (ht : Word Γ (fun i => Stack.saved (t i)))
    (c : ∀ i, GeneratorCoset (z i).H) (hc : ∀ i, (v i).search = some (c i)) :
    Plays Γ (fun i => (v i).log.flatMap (z i).wide.x.script)
      (fun i => Stack.advance (v i).move (t i)) := by
  let g := fun i => (c i).rep
  have rep := h.visible.rep (b := fun i => (v i).b) (e := fun i => (v i).e)
    (t := c) hb he hc
  have eq (i : α) : (v i).log = (z i).wide.log ((v i).impose (g i)) := by
    rw [Trial.log,hc]
  have allow := port.restrict (fun i => (z i).wide.used ((v i).impose (g i))) (by
    intro i q hq
    change q ∈ (v i).log
    rw [eq]
    exact hq)
  have run := h.visible.prepare (b := fun i => (v i).b) (u := g) (j := fun i => (v i).k)
    hb rep hj allow
  have next : Plays Γ (fun i => (z i).wide.visible ((v i).impose (g i)))
      (fun i => Stack.advance (.tail ((v i).child (g i))) (t i)) := by
    apply run.finish
    intro β e hw
    exact Stack.begin_word ((h.reindex e).next
      (p := fun i => (v (e i)).u.child (v (e i)).b (g (e i)) (v (e i)).k) hw) (ht.reindex e)
  apply next.congr (fun i => congrArg (List.flatMap (z i).wide.x.script) (eq i).symm)
  intro i
  rw [Trial.move,hc]

theorem enumeration_run_trial : EnumerationRuns (r := r) (a := a) trial := by
  apply enumeration_run_rule
  intro α Γ z k v t port hw ht
  obtain ⟨hp,hj⟩ := readPair hw
  have h := enumeration_parse (u := fun i => (v i).u) k hp
  obtain ⟨hb,he,hk⟩ := counters (j := fun i => (v i).s) hj
  have miss := h.visible.missed (b := fun i => (v i).b) (e := fun i => (v i).e) hb he
  apply Plays.cases miss
  · let f := @Subtype.val α (fun i => (v i).search = none)
    have out := Stack.resume_word (Word.const (Γ.reindex f) [false]) (ht.reindex f)
    apply (Plays.done out).congr
    · intro i
      rw [Trial.log,show (v (f i)).search = none from i.property]
      rfl
    · intro i
      rw [Trial.move,show (v (f i)).search = none from i.property]
  · let f := @Subtype.val α (fun i => (v i).search ≠ none)
    let c := fun i : {i // (v i).search ≠ none} =>
      (v (f i)).search.get (Option.isSome_iff_ne_none.mpr i.property)
    exact enumeration_trial_hit (v := fun i => v (f i)) (t := t ∘ f)
      (h.reindex f) (hb.reindex f) (he.reindex f) (hk.reindex f)
      (port.reindex f) (ht.reindex f) c
      (fun i => (Option.some_get (Option.isSome_iff_ne_none.mpr i.property)).symm)

theorem enumeration_executable (aut : Family a) : EnumerationRuns (r := r) (a := a) machine := by
  unfold machine entry
  apply EnumerationRuns.scan
  · apply EnumerationRuns.choose
    · exact @enumeration_run_trial r a
    apply EnumerationRuns.choose
    · exact @enumeration_run_low r a
    exact @enumeration_run_high r a aut
  exact @enumeration_run_complete r a

end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

variable {α : Type} {Γ : Context α}

theorem enumerationRun (aut : Family a) {z : α → Ground r a} (k : EnumerationReady Γ z)
    (s : ∀ i, Start (z i)) (hp : Word Γ (fun i => (s i).p.packet))
    (port : Permit Γ (fun i => (z i).wide) (fun i => (s i).worker)) :
    RunsAt Γ (fun i => (z i).wide) (fun i => (s i).worker) := by
  have n : Num Γ (fun i => (s i).p.n) :=
    Restrict.rows_num (t := fun i => (s i).p.board.packet) hp
  let c := Num.const Γ
  have v := k.home.size
  have N : Num Γ (fun i => (s i).N) :=
    (((((c 16).add (v.add (c 1))).add (Cap.fixed_power v 2)).add
      ((Cap.fixed_power k.data.size 14).add (c 1))).add (n.add (c 1))).add k.series.length
  have clock := (Cap.fixed_power (N.add (c 1)) 2).mul (Cap.fixed_power N 6)
  have eff := EnumerationRuns.effective (E := machine) (enumeration_executable aut) k
    (l := fun i => (z i).wide.log (s i).worker) port
  exact eff.plays (fun i => Stack.guarded (s i).trace
      ((z i).wide.used (s i).worker) (fun _ h => h))
    (enumeration_initial_word (b := fun i => (s i).p) k hp) (space_num N) clock (Cap.fixed_power N 7)
    (fun i => (s i).output)

end GI.Quartic.TableRAM.Primitive.Abelian.Traversal
