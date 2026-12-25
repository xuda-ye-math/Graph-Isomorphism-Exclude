module

public import GIMachine.Window.LogSquared.Response

@[expose] public section

/-!
# Static allocation for the ordinary window interface

Keep the original packet live across the nested call. Its shift is needed
to invert the successful witness. Both input registers are erased after
the final answer has been written.
-/

namespace GI.Faithful.Window.HJ
open RAM RAM.Formula RAM.Stacks

def inner (p : Ports) : Ports :=
  ⟨p.first,p.first+1,p.first+2,by omega,by omega,by omega⟩

variable (p : Ports)

theorem nested {s : RAM.State} (hs : p.ready s) (w : Bits) :
    (inner p).ready (s.set p.input w) := by
  have lt := p.reserve
  have openAt : ∀ j, p.first ≤ j → (s.set p.input w).reg j = [] := by
    intro j hj
    rw [RAM.State.set_other _ (by omega : j ≠ p.input),hs.2.2 _ hj]
  exact ⟨openAt _ le_rfl,openAt _ (Nat.le_succ _),fun j hj => openAt j
    (le_trans (Nat.le_add_right _ 2) hj)⟩

def incoming : Context Task := ⟨Unit, fun _ => Task.encode⟩

theorem prepare :
    ∃ code A k, ∀ (q : Task) (s : RAM.State), p.ready s →
      RunsTo code (s.set p.input q.encode)
        ((s.set p.input q.encode).set (inner p).input (ask q (directList q)))
        (A * (q.encode.length+1)^k) := by
  have lt := p.reserve
  obtain ⟨code,A,k,run⟩ := (requestWord (q := id) (Word.input incoming ())).compile
    (fun _ => p.input) p.first (p.first+2) (by intros; omega) (by omega) (fun _ => lt.ne)
  refine ⟨code,A,k,fun q s hs => ?_⟩
  have hn := nested p hs q.encode
  have r := run (s.set p.input q.encode) q q.encode.length
    (fun _ => RAM.State.set_here ..) (fun _ => le_rfl) hn.2.2
  rw [show (s.set p.input q.encode).reg p.first = [] from hn.1,List.append_nil] at r
  exact r

abbrev Pair := Σ q : Task, q.Reply

def outgoing : Context Pair :=
  ⟨Bool,fun b z => if b then respond z.1 z.2 else z.1.encode⟩

theorem finish :
    ∃ code A k, ∀ (q : Task) (r : q.Reply) (s : RAM.State), p.ready s →
      RunsTo code ((s.set p.input q.encode).set (inner p).output (respond q r))
        (((s.set p.input q.encode).set (inner p).output (respond q r)).set p.output (q.respond r))
        (A * (q.encode.length+(respond q r).length+1)^k) := by
  have li := p.reserve
  have lo := p.reserveOut
  have ne := p.apart
  let out := (inner p).output
  have ho : out = p.first+1 := rfl
  have hw := responseWord (q := Sigma.fst) (r := Sigma.snd)
    (Word.input outgoing false) (Word.input outgoing true)
  obtain ⟨code,A,k,run⟩ := hw.compile (fun b : Bool => if b then out else p.input) p.output (p.first+2)
    (by intro b; split <;> omega) (by omega) (by intro b; split <;> omega)
  refine ⟨code,A,k,fun q r s hs => ?_⟩
  let t := (s.set p.input q.encode).set out (respond q r)
  have h := run t ⟨q,r⟩ (q.encode.length+(respond q r).length)
    (by intro b; cases b <;> simp [outgoing,t,show p.input ≠ out by omega])
    (by intro b; cases b <;> simp [outgoing])
    (by
      intro j hj
      dsimp only [t]
      rw [RAM.State.set_other _ (by omega : j ≠ out),
        RAM.State.set_other _ (by omega : j ≠ p.input),hs.2.2 j (by omega)])
  have empty : t.reg p.output = [] := by
    dsimp only [t]
    rw [RAM.State.set_other _ (by omega : p.output ≠ out),
      RAM.State.set_other _ ne.symm,hs.2.1]
  rw [empty,List.append_nil] at h
  exact h

end GI.Faithful.Window.HJ
