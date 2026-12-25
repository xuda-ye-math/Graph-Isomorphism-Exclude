module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Segment
public import Isomorphism.SingleExponential.Projection.Walk.Read
public import Isomorphism.SingleExponential.Projection.Walk.Bounds
public import Isomorphism.SingleExponential.Projection.Walk.Interface
public import Isomorphism.First.Quartic.Projection.Listed.Program
public import GIMachine.First.Layer.Mark

@[expose] public section

/-!
# Terminal comparison on the trivial quotient

The terminal denominator is the full cover group. Its quotient has
one element, although the action on the block positions is retained.
The supplied cap bounds both that order and the subset count.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables Formula First ShortRead
open GI.SingleExponential.Inflation (capacity enough reserve)
open GI.RAM.QuarticProjection.Inflation (segment_word segment_restore)

namespace Entry

structure Job where
  d : ℕ
  N : ℕ
  t : TopQuestion d
  B : Slice t.J
  full : B.group = ⊤
  positive : 0 < N

variable (j : Job)

theorem Job.above : j.t.J.cover.denominator ≤ j.B.group := by rw [j.full]; exact le_top

def input := initial j.N j.t j.B
def output := Cyclic.pairs j.t (Inflated.entry j.t j.B j.full).data

theorem positions : 2^j.t.q ≤ reserve j.d j.N :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) j.t.short).trans
    (Nat.le_mul_of_pos_right _ j.positive)

theorem entry_word {Γ : Context Job} (h : Word Γ input) : Word Γ output := by
  obtain ⟨w,l⟩ := read_initial (t := Job.t) (N := Job.N) (B := Job.B) h
  obtain ⟨hc,v⟩ := parse_capped (N := Job.N) (t := Job.t) w
  have p := (parse_project (N := Job.N) (t := Job.t) v).2
  let y := fun j : Job => j.t.segment j.B j.above
  have q := parseExact (p := fun j => (y j).packet)
    (segment_word (t := Job.t) Job.B Job.above p l)
  have order : ∀ j, (y j).J.order ≤ reserve j.d j.N := by
    intro j
    change (j.t.segment j.B j.above).J.order ≤ _
    rw [Inflated.entry_order j.above j.full]
    exact (Nat.one_le_pow _ _ (by decide)).trans (positions j)
  have a := Listed.fromPacket (t := y) q hc order positions
  exact segment_restore (t := Job.t) Job.B Job.above p q (fun j => (y j).listed) a

def routine : Level.Routine input output := Level.compile (entry_word (Restrict.input input))

end Entry

def entryProgram (k i : ℕ) : EntryProgram k i where
  code := Entry.routine.code (k+3)
  C := Entry.routine.A
  b := 5*Entry.routine.b
  run := by
    intro d hd N t h _ B ht s _ clean
    have hN := t.min_measure.trans h.1
    let j : Entry.Job := ⟨d,N,t,B,ht,by omega⟩
    have hh : high (k+3) (s.set 0 (initial N t B)) :=
      fun u hu => (s.set_other (by omega : u ≠ 0) _).trans (clean u (.inr (by omega)))
    have r := Entry.routine.run (k+3) j _ hh (State.set_here ..)
    rw [State.set_set] at r
    have hc := enough (d := d) i hN
    have hl : (initial N t B).length + 1 ≤ (capacity d i N)^5 :=
      Size.plus (by omega) (initial_bound h B) (Size.one (by omega : 1 ≤ capacity d i N))
    apply r.mono
    rw [pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)

end GI.RAM.QuarticProjection.SingleExponential.Inflation
