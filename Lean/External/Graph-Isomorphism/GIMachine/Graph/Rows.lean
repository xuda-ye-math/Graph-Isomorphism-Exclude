module

public import GIMachine.Graph.Row

@[expose] public section

/-!
# Reading all degrees of a graph

The program traverses the actual length-prefixed rows. No predicate on
the graph or ordering is needed to calculate the maximum length.
-/

namespace GI.RAM.Degree

variable {n : Nat}

def payload (rows : List (List (Fin n))) : Bits := rows.flatMap rowCode

def longest : List (List (Fin n)) → Nat
  | [] => 0
  | x :: xs => max x.length (longest xs)

theorem longest_le (rows : List (List (Fin n))) (d : Nat) :
    longest rows ≤ d ↔ ∀ x ∈ rows, x.length ≤ d := by
  induction rows with
  | nil => simp [longest]
  | cons x xs ih => simp [longest, ih]

theorem longest_ofFn (r : Rows n) : longest (List.ofFn r) = r.degree := by
  have h (d : Nat) : longest (List.ofFn r) ≤ d ↔ r.degree ≤ d := by
    simp [longest_le, Rows.degree, Finset.sup_le_iff, List.mem_ofFn]
  exact Nat.le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem rows_eq (r : Rows n) :
    (Codec.rows n).put r = Codec.nat.put n ++ payload (List.ofFn r) := by
  change Codec.nat.put (List.ofFn r).length ++ payload (List.ofFn r) = _
  rw [List.length_ofFn]

def scan : Program := .loop (.nonempty 2) (.seq row (.op (.pop 2)))

theorem scan_exec (s : State) (rows : List (List (Fin n))) (tail : Bits) (a : Nat)
    (hi : s.reg 0 = payload rows ++ tail) (ha : s.reg 1 = ones a)
    (hn : s.reg 2 = ones rows.length) (hc : Clean s) :
    RunsTo scan s (((s.set 0 tail).set 1 (ones (max (longest rows) a))).set 2 [])
      (46 * (payload rows).length + 1) := by
  induction rows generalizing s a with
  | nil =>
    change s.reg 0 = tail at hi
    change s.reg 2 = [] at hn
    rw [s.set_eq hi, longest, Nat.zero_max, s.set_eq ha, s.set_eq hn]
    exact (Executes.loop_stop (by simp [Test.eval, hn])).within
  | cons x xs ih =>
    have hlist : payload (x :: xs) = rowCode x ++ payload xs := rfl
    rw [hlist, List.append_assoc] at hi
    rw [List.length_cons, ones_succ] at hn
    let u := (s.set 0 (payload xs ++ tail)).set 1 (ones (max x.length a))
    have e := row_exec s x _ a hi ha hc
    have pop : Executes (.op (.pop 2)) u (u.set 2 (ones xs.length)) 1 := by
      simpa [Op.apply, Op.cost, u, hn] using Executes.op u (.pop 2)
    have clean : Clean (u.set 2 (ones xs.length)) :=
      ⟨by simp [u, hc.r3], by simp [u, hc.r4], by simp [u, hc.r5]⟩
    have rest := ih _ (max x.length a) (by simp [u]) (by simp [u]) (State.set_here ..) clean
    have h := RunsTo.loop_step (b := .nonempty 2) (by simp [Test.eval, hn])
      (e.seq pop.within) rest
    have max_eq : max (longest xs) (max x.length a) = max (longest (x::xs)) a := by
      rw [longest]
      omega
    simp only [u, State.swap_set _ (show 2 ≠ 0 by decide), State.swap_set _ (show 2 ≠ 1 by decide),
      State.swap_set _ (show 1 ≠ 0 by decide), State.set_set, max_eq] at h
    exact h.mono (by rw [hlist, List.length_append, rowCode_length]; omega)

def graph : Program := .seq (readUnary 0 2) scan

theorem graph_exec (s : State) (r : Rows n) (tail : Bits) (a : Nat)
    (hi : s.reg 0 = (Codec.rows n).put r ++ tail) (ha : s.reg 1 = ones a)
    (hn : s.reg 2 = []) (hc : Clean s) :
    RunsTo graph s ((s.set 0 tail).set 1 (ones (max r.degree a)))
      (46 * ((Codec.rows n).put r).length) := by
  rw [rows_eq, List.append_assoc] at hi
  have h := readUnary_exec s (show 0 ≠ 2 by decide) n _ hi
  rw [hn, List.append_nil] at h
  let u := (s.set 0 (payload (List.ofFn r) ++ tail)).set 2 (ones n)
  have body := scan_exec u (List.ofFn r) tail a (by simp [u]) (by simp [u, ha]) (by simp [u])
    ⟨by simp [u, hc.r3], by simp [u, hc.r4], by simp [u, hc.r5]⟩
  have e := h.within.seq body
  simp only [u, longest_ofFn, State.swap_set _ (show 0 ≠ 2 by decide),
    State.swap_set _ (show 1 ≠ 2 by decide), State.set_set, s.set_eq hn] at e
  exact e.mono (by rw [rows_eq, List.length_append, Codec.nat_length]; omega)

end GI.RAM.Degree
