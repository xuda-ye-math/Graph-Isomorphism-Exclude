module

public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Turn
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Sticky
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Schedule

@[expose] public section

/-!
# Replaying the visible prefix of an abelian series

At each reverse index the forward search recovers the next interval.
The stored pair and tape are sufficient to compute the next event.
All later iterations on an interrupted run preserve that request.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Session

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Faithful GI.Quartic.Large.Linear
open scoped List

variable {k b : ℕ} {A : Solver k} {ha : Priced A b}

theorem requested (s : Session A ha) (i : ℕ) (hi : i ≤ s.N) :
    Good s.x s.h.f (s.asked i) := by
  intro q hq
  apply s.goodAt (i+1)
  rw [(s.follows i hi).1]
  exact List.mem_append_right _ hq

theorem validInput (s : Session A ha) (i : ℕ) (hi : i ≤ s.N) :
    s.x.sample.t.Valid (s.atLevel (i+1)).next.B (s.value i) := by
  rw [s.next i hi]
  exact s.validAt i

theorem part (s : Session A ha) (i : ℕ) (hi : i ≤ s.N)
    (h : (s.state i).headD false = false) :
    let a := s.path i
    let t := s.asked i
    s.h.past a t ++ s.h.future a t = t ∧
    (s.h.future a t ≠ [] → s.h.tapeAt (a ++ t).length = []) ∧
    s.h.tapeAt a.length = tape s.x s.h.f (s.h.past a t) ++ s.h.tapeAt (a ++ t).length :=
  s.h.splitAt _ _ s.given (by rw [← (s.follows i hi).1]; exact s.used _) ((s.h.ready _ _).mp h)

theorem report (s : Session A ha) (i : ℕ) (hi : i ≤ s.N)
    (h : (s.state i).headD false = false) :
    s.state (i+1) =
      event (Driver.frame (s.x.sample.pairs ((s.leg i).run s.h.f)) ++
        s.h.tapeAt (s.path i ++ s.asked i).length)
        (questions s.x (s.h.future (s.path i) (s.asked i))) := by
  rw [state,(s.follows i hi).1,(s.follows i hi).2]
  exact s.h.extend _ _ _ ((s.h.ready _ _).mp h)

variable {α : Type} {Γ : Formula.Context α} (build : Build A ha) (s : α → Session A ha)
    (src : Source Γ (fun a => (s a).x))
    (lower : Word Γ (fun a => ((s a).x.F.partSlice (some false)).generatorBits))
    (upper : Word Γ (fun a => (s a).x.F.leftover.generatorBits))

include src

theorem count : Num Γ (fun a => (s a).N) := First.Cap.fixed_power src.engine.n 2

include build lower upper

theorem step (i : α → ℕ) (idx : Num Γ i) (hi : ∀ a, i a ≤ (s a).N)
    (done : ∀ a, ((s a).state (i a)).headD false = false)
    (old : Word Γ (fun a => (s a).state (i a))) :
    Word Γ (fun a => (s a).state (i a+1)) := by
  let q := fun a => (s a).atLevel (i a+1)
  let y := fun a => (s a).value (i a)
  let p := fun a => (s a).path (i a)
  let t := fun a => (s a).asked (i a)
  let one := Num.const Γ 1
  have located := Cursor.atIndex (fun a => Cursor.root (s a).x) src.engine lower upper
    (fun _ => Cursor.built _) (((count s src).add one).sub (idx.add one))
  have data : Word Γ (fun a =>
      Driver.frame ((s a).x.sample.pairs (y a)) ++ (s a).h.tapeAt (p a).length) := by
    apply (old.drop one).congr
    intro a
    have h := ((s a).h.ready _ _).mp (done a)
    rw [state,(s a).h.done _ _ h]
    rfl
  obtain ⟨hy,rest⟩ := Fields.split data
  have split := fun a => (s a).part _ (hi a) (done a)
  have out := Cursor.turn (x := fun a => (s a).x) build q y (fun a => (s a).h.f)
    (fun a => (s a).h.past (p a) (t a)) (fun a => (s a).h.future (p a) (t a))
    (fun a => (s a).h.tapeAt (p a ++ t a).length) src located upper
    (fun a => (s a).built _) hy (fun a => (s a).validInput _ (hi a))
    (fun a => (s a).requested _ (hi a)) (fun a => (split a).1)
    (fun a => (split a).2.1) (rest.congr fun a => (split a).2.2)
  exact out.congr fun a => ((s a).report _ (hi a) (done a)).symm

theorem iterate (hz : Word Γ (fun a => (s a).x.sample.pairs (s a).z))
    (ht : Word Γ (fun a => (s a).h.tapeAt 0)) :
    Word Γ (fun a => (s a).state ((s a).N+1)) := by
  have init : Word Γ (fun a => (s a).state 0) :=
    ((Word.bit _ false).append ((Fields.frame_word hz).append ht)).congr
      fun a => (s a).initial.symm
  have advance : Sticky.Step Γ (fun a => (s a).N) (fun a => (s a).state) := by
    intro β Δ e inc
    exact step build (fun i => s (e i)) (src.weaken inc) (lower.weaken inc) (upper.weaken inc)
  have bound := ((((Num.const _ 2).mul src.engine.pairLimit).add
    (Num.const _ 1)).add ht.length).add (Num.const _ 1)
  exact Sticky.iterate (w := fun a => (s a).state) init (count s src) advance
    (fun a => by rw [(s a).initial]; rfl) (fun a => (s a).hold) bound
    (fun a i _ => (s a).bound i)

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Session
