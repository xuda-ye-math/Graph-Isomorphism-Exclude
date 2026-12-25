module

public import GIMachine.Quartic.Aligned.Joined.Control
public import Isomorphism.First.Alternative.Candidate.Source.Eval

@[expose] public section

/-!
# Synchronous execution on the shared request register

Each short request may expand to an ordered list of actual calls.
We record the local cost of the expansion separately. Neither
quantity is accessible to the executing program.
-/

namespace GI.Quartic.Joined

open GI.RAM GI.RAM.QuarticJoined
open GI.Graph.FirstPlans.Alternative.Candidate.Source

structure Bus (k : ℕ) (E X L : Type*) where
  channel : Channel X E
  base : Stores E
  free : ∀ a, First.high k (base a)
  clean : ∀ w, channel.Good (fun a => (base a).set 0 w)
  trace : L → List X
  cost : L → ℕ

namespace Bus

variable {k : ℕ} {E X L : Type*} (B : Bus k E X L)

def slot (w : Bits) : Stores E := fun a => (B.base a).set 0 w

def Runs (p : Block) (w u : Bits) (l : List L) (n : ℕ) : Prop :=
  ∃ t, Eval B.channel p (B.slot w) (B.slot u) (l.flatMap B.trace) t ∧
    t ≤ n + (l.map B.cost).sum

variable {p q : Block} {w u v : Bits} {l r : List L} {m n : ℕ}

theorem basic {a : Program}
    (h : ∀ s, First.high k s → RunsTo a (s.set 0 w) (s.set 0 u) n) :
    B.Runs (.basic a) w u [] n :=
  ⟨_,.basic (fun i => h _ (B.free i)) (B.clean u),le_rfl⟩

theorem pop (b : Bool) (w : Bits) :
    B.Runs Pipeline.discard (b::w) w [] 1 := by
  apply B.basic
  intro s _
  have h := Executes.op (s.set 0 (b::w)) (.pop 0)
  simp only [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at h
  exact h.within

theorem push (b : Bool) (w : Bits) :
    B.Runs (Pipeline.mark b) w (b::w) [] 1 := by
  apply B.basic
  intro s _
  have h := Executes.op (s.set 0 w) (.push 0 b)
  simp only [Op.apply,Op.cost,State.set_here,State.set_set] at h
  exact h.within

theorem skip (w : Bits) : B.Runs (.basic .skip) w w [] 1 :=
  B.basic (fun _ _ => (Executes.skip _).within)

theorem halt (p : Block) (w : Bits) :
    B.Runs (.loop (.top 0) p) (false::w) (false::w) [] 1 :=
  ⟨_,.stop (B.clean _) (fun _ => by simp [Test.eval,slot]),le_rfl⟩

variable {B}

theorem Runs.le (h : B.Runs p w u l m) (hb : m ≤ n) : B.Runs p w u l n := by
  obtain ⟨t,he,ht⟩ := h
  exact ⟨t,he,ht.trans (Nat.add_le_add_right hb _)⟩

theorem Runs.seq (h : B.Runs p w u l m) (g : B.Runs q u v r n) :
    B.Runs (.seq p q) w v (l++r) (1+m+n) := by
  obtain ⟨_,he,ht⟩ := h
  obtain ⟨_,ge,gt⟩ := g
  unfold Runs
  rw [List.flatMap_append,List.map_append,List.sum_append]
  exact ⟨_,.seq he ge,by omega⟩

theorem Runs.step (h : B.Runs p (true::w) u l m) (g : B.Runs (.loop (.top 0) p) u v r n) :
    B.Runs (.loop (.top 0) p) (true::w) v (l++r) (1+m+n) := by
  obtain ⟨_,he,ht⟩ := h
  obtain ⟨_,ge,gt⟩ := g
  unfold Runs
  rw [List.flatMap_append,List.map_append,List.sum_append]
  exact ⟨_,.step (B.clean _) (fun _ => by simp [Test.eval,slot]) he ge,by omega⟩

theorem Runs.yes (q : Block) (h : B.Runs p w u l n) :
    B.Runs (Pipeline.branch p q) (true::w) u l (1+(1+1+n)) := by
  obtain ⟨_,he,ht⟩ := (B.pop true w).seq h
  rw [List.nil_append] at ht
  exact ⟨_,.branch (f := true) (fun _ => by simp [Test.eval,slot]) he,by omega⟩

theorem Runs.no (p : Block) (h : B.Runs q (false::w) u l n) :
    B.Runs (Pipeline.branch p q) (false::w) u l (1+n) := by
  obtain ⟨_,he,ht⟩ := h
  exact ⟨_,.branch (f := false) (fun _ => by simp [Test.eval,slot]) he,by omega⟩

end Bus

end GI.Quartic.Joined
