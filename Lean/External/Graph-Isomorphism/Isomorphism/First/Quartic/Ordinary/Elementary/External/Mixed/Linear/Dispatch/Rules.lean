module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Decision
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Return
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.BatchResult
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.BatchTrace

@[expose] public section

/-!
# Uniform instruction set for the subspace stack

Each method receives only its tagged input and, at resumption, one
answer. The scalar and residual formulas are fixed across all frame
dimensions and all solvable linear images.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Solvable.Control (forward leave catalogue admitted forward_runs leave_runs
  runs_of_range catalogue_runs)

open Derivation

structure Positive where
  X : Job
  hn : 0 < X.N.dimension
  out : Bits

structure Abelian extends Positive where
  ha : X.N.Abelian

structure Narrow where
  X : Job
  k : ℕ
  B : X.N.Family k
  out : Bits

structure Terminal where
  X : Job
  hs : X.N.action.Scalar

def Positive.child (t : Positive) := select t.X (t.X.N.search t.hn).decision
def Positive.rule (t : Positive) := forward t.X.packet t.child t.out

def Abelian.child (t : Abelian) := simple t.X (t.X.N.abelianChoice t.hn t.ha)
def Abelian.rule (t : Abelian) := forward t.X.packet t.child t.out

def Narrow.child (t : Narrow) := reduce t.X t.k t.B
def Narrow.rule (t : Narrow) := forward (narrowBody t.X t.k t.B) t.child t.out

def Terminal.reply (t : Terminal) := result t.X.toFrame (t.X.scalar t.hs)
def Terminal.rule (t : Terminal) : Rule := ⟨t.X.packet,t.reply,none⟩

def method : ℕ → Rule → Prop
  | 0 => fun r => r ∈ Set.range leave
  | 1 => accepts Positive.rule
  | 2 => accepts Abelian.rule
  | 3 => accepts Narrow.rule
  | 4 => accepts Terminal.rule
  | 5 => Split.acceptDivide
  | 6 => Split.accept
  | 7 => Batch.accept
  | _ => fun _ => False

def valid := catalogue 8 method

theorem leave_ok (w : Bits) : valid (prepend 0 (leave w)) :=
  admitted (r := method) (by decide) (show leave w ∈ Set.range leave from ⟨w,rfl⟩)

theorem Positive.ok (x : Positive) : valid (prepend 1 x.rule) :=
  admitted (r := method) (by decide) (show accepts Positive.rule x.rule from ⟨x,rfl⟩)

theorem Abelian.ok (x : Abelian) : valid (prepend 2 x.rule) :=
  admitted (r := method) (by decide) (show accepts Abelian.rule x.rule from ⟨x,rfl⟩)

theorem Narrow.ok (x : Narrow) : valid (prepend 3 x.rule) :=
  admitted (r := method) (by decide) (show accepts Narrow.rule x.rule from ⟨x,rfl⟩)

theorem Terminal.ok (x : Terminal) : valid (prepend 4 x.rule) :=
  admitted (r := method) (by decide) (show accepts Terminal.rule x.rule from ⟨x,rfl⟩)

theorem split_ok (r : Rule) (h : Split.acceptDivide r) : valid (prepend 5 r) :=
  admitted (r := method) (by decide) h

theorem join_ok (r : Rule) (h : Split.accept r) : valid (prepend 6 r) :=
  admitted (r := method) (by decide) h

theorem batch_ok (r : Rule) (h : Batch.accept r) : valid (prepend 7 r) :=
  admitted (r := method) (by decide) h

open Formula Image GI.RAM.Quartic.Aligned.Common
open Derivation (Runs)

theorem Positive.runs : Runs (accepts Positive.rule) := by
  apply forward_runs (fun x => x.X.packet) Positive.child Positive.out
  intro α Γ x hw
  have h := Input.read (X := fun a => (x a).X) hw
  exact select_word h _ (h.toData.choose (fun a => (x a).hn))

theorem Abelian.runs : Runs (accepts Abelian.rule) := by
  apply forward_runs (fun x => x.X.packet) Abelian.child (fun x => x.out)
  intro α Γ x hw
  have h := Input.read (X := fun a => (x a).X) hw
  exact simple_word h _ (h.toData.abelianChoice (fun a => (x a).hn) (fun a => (x a).ha))

theorem Narrow.runs : Runs (accepts Narrow.rule) := by
  apply forward_runs (fun x => narrowBody x.X x.k x.B) Narrow.child Narrow.out
  intro α Γ x hw
  have hk : Num Γ (fun a => (x a).k) := hw.headField.congr fun _ => field_zero _ _
  have tail : Word Γ (fun a => Driver.frame (Family.packet (x a).X.toFrame (x a).B) ++
      (x a).X.packet) := (hw.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  obtain ⟨hb,hx⟩ := Fields.split tail
  exact reduce_word (Input.read (X := fun a => (x a).X) hx) (fun a => (x a).k)
    (fun a => (x a).B) hk hb

theorem Terminal.runs : Runs (accepts Terminal.rule) := by
  apply runs_of_range
  · intro α Γ x hw
    have h := Input.read (X := fun a => (x a).X) hw
    have ans := h.scalar (fun a => (x a).hs)
    exact (Word.bit Γ false).append (Affine.Nonprincipal.shorten (fun a => (x a).X.view)
      (fun a => (x a).X.scalar (x a).hs) h.toData.degree ans)
  · intro α Γ x l hc _ _
    apply (Word.const Γ []).congr
    intro a
    exact False.elim (Option.some_ne_none _ (hc a).symm)

theorem runs : Runs valid := by
  apply catalogue_runs
  intro i hi
  interval_cases i
  · exact leave_runs
  · exact Positive.runs
  · exact Abelian.runs
  · exact Narrow.runs
  · exact Terminal.runs
  · exact Split.runsDivide
  · exact Split.runs
  · exact Batch.runs


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow
