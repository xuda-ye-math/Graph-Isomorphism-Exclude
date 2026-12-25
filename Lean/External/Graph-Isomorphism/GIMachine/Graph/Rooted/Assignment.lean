module

public import GIMachine.Graph.Rooted.Formula.Field

@[expose] public section

/-!
# Polynomial assignments to a bounded set of visible registers

An assignment first evaluates its expression into a temporary register
in reverse order. It can then clear the old destination and move the
answer back. Thus even an expression reading its own destination is
allowed. The saved word of the outer traversal is invisible.
-/

namespace GI.RAM.Rooted

open Formula

def visible (i : ℕ) : Prop :=
  i = 0 ∨ i = 3 ∨ i = 7 ∨ i = 9 ∨ i = 24 ∨ 31 ≤ i ∧ i ≤ 36

def ports : Context State := ⟨{i // visible i},fun i s => s.reg i.val⟩

def Free (deg : ℕ) (s : State) : Prop := ∀ i, deg < i → s.reg i = []

structure Ready (deg n : ℕ) (s : State) : Prop where
  free : Free deg s
  size : ∀ i, visible i → (s.reg i).length ≤ n

def Implements (deg : ℕ) (F : State → State) : Prop :=
  ∃ (p : Program) (b : ℕ → ℕ), Poly b ∧ ∀ s n, Ready deg n s →
    RunsTo p s (F s) (b n) ∧ Free deg (F s)

def assign (i : ℕ) (f : State → Bits) (s : State) := s.set i (f s)

variable {deg n i : ℕ} {s : State} {F H : State → State}

theorem read (hi : visible i) : Word ports (fun s => s.reg i) :=
  Word.input ports ⟨i,hi⟩

theorem visible.lt (h : visible i) (hd : 40 ≤ deg) : i < deg := by
  unfold visible at h
  omega

theorem Free.set (h : Free deg s) (hi : i ≤ deg) (b : Bits) : Free deg (s.set i b) :=
  fun j hj => (s.set_other (by omega) _).trans (h j hj)

theorem Ready.set (h : Ready deg n s) (hi : i ≤ deg) {b : Bits} (hb : b.length ≤ n) :
    Ready deg n (s.set i b) := by
  refine ⟨h.free.set hi b,fun j hj => ?_⟩
  by_cases e : j = i
  · subst j
    rwa [State.set_here]
  · rw [State.set_other _ e]
    exact h.size j hj

theorem Implements.thenDo (a : Implements deg F) (b : Implements deg H) :
    Implements deg (fun s => H (F s)) := by
  obtain ⟨p,c,hc,run⟩ := a
  obtain ⟨q,d,hd,done⟩ := b
  refine ⟨.seq p q,_,((Poly.const 1).add hc).add (hd.comp (Poly.input.add hc)),?_⟩
  intro s n h
  obtain ⟨r,free⟩ := run s n h
  have ready : Ready deg (n+c n) (F s) :=
    ⟨free,fun i hi => (Driver.register_length r i).trans (Nat.add_le_add_right (h.size i hi) _)⟩
  obtain ⟨t,free'⟩ := done (F s) _ ready
  exact ⟨r.seq t,free'⟩

private def layout (deg : ℕ) (hd : 40 ≤ deg) : Layout ports where
  reg i := i.val
  dst := deg+1
  base := deg+2
  below i := (visible.lt i.property hd).trans (by omega)
  output := by omega
  apart i := ((visible.lt i.property hd).trans (Nat.lt_succ_self _)).ne

theorem write (hd : 40 ≤ deg) (hi : visible i) {f : State → Bits} (hw : Word ports f) :
    Implements deg (assign i f) := by
  obtain ⟨p,b,hb,run⟩ := hw.reverse (layout deg hd)
  refine ⟨.seq p (.seq (clear i) (transfer (deg+1) i)),_,
    (((Poly.const 6).mul hb).add ((Poly.const 2).mul Poly.input)).add (Poly.const 4),?_⟩
  intro s n h
  have lt := hi.lt hd
  have a := run s s n ⟨fun _ => rfl,fun j => h.size _ j.property,
    fun j hj => h.free j (Nat.le_of_lt hj)⟩
  change RunsTo p s (s.set (deg+1) ((f s).reverse ++ s.reg (deg+1))) (b n) at a
  have z := h.free (deg+1) (by omega)
  rw [z,List.append_nil] at a
  have len := Driver.register_length a (deg+1)
  rw [State.set_here,z,List.length_nil, Nat.zero_add] at len
  have sep : deg+1 ≠ i := by omega
  have c := clear_exec (s.set (deg+1) (f s).reverse) i (s.reg i) (State.set_other _ sep.symm _)
  rw [State.swap_set _ sep] at c
  have m := transfer_exec ((s.set i []).set (deg+1) (f s).reverse) sep _
    (State.set_here ..)
  rw [State.set_set,State.set_eq _ (h.free.set lt.le [] _ (by omega)),
    State.set_other _ sep.symm,State.set_here,List.append_nil,List.reverse_reverse,State.set_set] at m
  have bnd := h.size _ hi
  exact ⟨(a.seq (c.within.seq m.within)).mono (by omega),h.free.set lt.le _⟩

theorem erase (hd : 40 ≤ deg) (hi : visible i) :
    Implements deg (fun s => s.set i []) :=
  write hd hi (Word.const _ [])

end GI.RAM.Rooted
