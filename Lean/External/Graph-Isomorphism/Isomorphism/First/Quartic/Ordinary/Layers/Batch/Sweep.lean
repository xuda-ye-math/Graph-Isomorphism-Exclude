module

public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Cursor

@[expose] public section

/-!
# Completed prefixes and the first interrupted component

The sweep uses one step per index and never grows the reply tape.
It reaches the end exactly when every component has returned.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common GI.RAM.First.Image

namespace Batch

variable {n : ℕ} {l : Fin n → Script} {b : Bool} {v w : Bits}

namespace Cursor

variable (x : Cursor l b v)

theorem advance_or_stay : x.next.pos = x.pos + 1 ∨ x.next = x := by
  by_cases g : x.pos < n
  · cases e : (x.port g).complete with
    | false => exact .inr (x.paused g e)
    | true => exact .inl (x.advanced g e).1
  exact .inr (x.stopped g)

theorem interrupted (g : x.pos < n) (hs : x.next = x) :
    b = false ∧ Served (l ⟨x.pos,g⟩) x.rest false v := by
  cases e : (x.port g).complete with
  | false =>
    obtain ⟨hb,hy⟩ := (x.port g).pause e
    have a := (x.port g).visit
    rw [e,hy] at a
    exact ⟨hb,a⟩
  | true =>
    have a := (x.advanced g e).1
    rw [hs] at a
    exact (Nat.ne_of_lt (Nat.lt_succ_self _) a).elim

theorem completed (hb : b = true) (g : x.pos < n) :
    x.next.pos = x.pos + 1 ∧ Served (l ⟨x.pos,g⟩) x.rest true x.next.rest := by
  cases e : (x.port g).complete with
  | false =>
    have a := ((x.port g).pause e).1
    rw [hb] at a
    contradiction
  | true =>
    obtain ⟨hp,hy⟩ := x.advanced g e
    have a := (x.port g).visit
    rw [e,← hy] at a
    exact ⟨hp,a⟩

end Cursor

variable (h : Served ((List.finRange n).flatMap l) w b v)

def sweep : ℕ → Cursor l b v
  | 0 => .start h
  | k+1 => (sweep k).next

theorem bound (k : ℕ) : (sweep h k).rest.length ≤ w.length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (sweep h k).smaller.trans ih

theorem reached (k : ℕ) :
    (sweep h k).pos = k ∨ (sweep h k).next = sweep h k := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih =>
    rw [sweep]
    rcases ih with hp | hu
    · rcases (sweep h k).advance_or_stay with g | g
      · exact .inl (by rw [g,hp])
      · exact .inr (congrArg Cursor.next g)
    exact .inr (congrArg Cursor.next hu)

theorem exact_position (hb : b = true) (k : ℕ) (hk : k ≤ n) :
    (sweep h k).pos = k := by
  rcases reached h k with p | p
  · exact p
  by_cases g : (sweep h k).pos < n
  · have a := ((sweep h k).interrupted g p).1
    rw [hb] at a
    contradiction
  have below : (sweep h k).pos ≤ k := by
    clear p g hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [sweep]
      rcases (sweep h k).advance_or_stay with e | e
      · rw [e]
        exact Nat.succ_le_succ ih
      rw [e]
      exact ih.trans (Nat.le_succ _)
  omega

theorem component (hb : b = true) (i : Fin n) :
    Served (l i) (sweep h i.val).rest true (sweep h (i.val+1)).rest := by
  have p := exact_position h hb i.val i.isLt.le
  have q := ((sweep h i.val).completed hb (by rw [p]; exact i.isLt)).2
  rw [show (⟨(sweep h i.val).pos,_⟩ : Fin n) = i from Fin.ext p] at q
  exact q

theorem missing (g : (sweep h n).pos < n) :
    b = false ∧ Served (l ⟨(sweep h n).pos,g⟩) (sweep h n).rest false v :=
  (sweep h n).interrupted g ((reached h n).resolve_left g.ne)

end Batch

end GI.Quartic.OrdinaryRAM.Regular.Layers

