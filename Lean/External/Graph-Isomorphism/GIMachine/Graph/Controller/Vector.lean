module

public import GIMachine.Graph.Controller.Statistics

@[expose] public section

/-!
# Writing a length-prefixed array of counters

Each evaluation yields a unary value in a private register. It is
immediately prepended as a self-delimiting field and consumed.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n table len dst out fee cap : ℕ} {s : State} {r : Rows n} {p : Program}

def header (dst : ℕ) : Program := .seq (.op (.push dst false)) (copy 7 dst 6)
def fieldBody (out dst : ℕ) (p : Program) : Program := .seq p (prependUnary out dst)
def vector (out dst : ℕ) (p : Program) : Program :=
  .seq (tabulate 7 9 6 (fieldBody out dst p)) (header dst)

def fieldBodyFee (cap fee : ℕ) := 1 + fee + (5*cap+3)
def vectorFee (n cap fee : ℕ) := 1 + tableFee n (fieldBodyFee cap fee) + (13*n+5)

theorem header_exec (hd : 24 ≤ dst) (h₆ : s.reg 6 = []) (h₇ : s.reg 7 = ones n) :
    Executes (header dst) s (s.set dst (Codec.nat.put n ++ s.reg dst)) (13*n+5) := by
  let u := s.set dst (false :: s.reg dst)
  have c := copy_exec u (i := 7) (j := dst) (k := 6)
    (by omega) (by decide) (by omega) (by simp [u,show 6 ≠ dst by omega,h₆])
  rw [show u.reg 7 = ones n by simp [u,show 7 ≠ dst by omega,h₇],ones_length,
    show u.reg dst = false :: s.reg dst from State.set_here ..] at c
  have h := (Executes.op s (.push dst false)).seq c
  simp only [Op.cost,u,State.set_set] at h
  rw [wire_unary,show 13*n+5 = 1+1+(13*n+3) by omega]
  exact h

def Counter (table : ℕ) (r : Rows n) (len out : ℕ) (p : Program)
    (v : Fin n → ℕ) (fee : ℕ) : Prop :=
  ∀ (s : State), Area s table r len → ∀ a : Fin n, s.reg 9 = ones (a.val+1) →
    RunsTo p s (s.set out (ones (v a))) fee

theorem fieldBody_run (h : Area s table r len) (hd : 24 ≤ dst) (ho : out = 22 ∨ out = 23)
    (v : Fin n → ℕ) (hv : Counter table r len out p v fee) (bound : ∀ a, v a ≤ cap) :
    Writes s 9 dst (fieldBody out dst p) (fun a => Codec.nat.put (v a)) (fieldBodyFee cap fee) := by
  intro a tail
  let u := (s.set dst tail).set 9 (ones (a.val+1))
  have hu : Area u table r len :=
    (h.set (i := dst) (by omega) _).set (i := 9) (by omega) _
  have he : u.reg out = [] := by rcases ho with rfl|rfl; exact hu.accumulator; exact hu.record
  have run := hv u hu a rfl
  have write := prependUnary_exec (u.set out (ones (v a))) (show out ≠ dst by omega) (v a) (State.set_here ..)
  rw [State.set_set,u.set_eq he,State.set_other _ (show dst ≠ out by omega),
    show u.reg dst = tail by simp [u,show dst ≠ 9 by omega]] at write
  have e := run.seq write.within
  unfold u at e
  rw [State.swap_set _ (show 9 ≠ dst by omega),State.set_set] at e
  exact e.mono (by have := bound a; unfold fieldBodyFee; omega)

theorem vector_run (h : Area s table r len) (hd : 24 ≤ dst) (ho : out = 22 ∨ out = 23)
    (h₉ : s.reg 9 = []) (v : Fin n → ℕ) (hv : Counter table r len out p v fee)
    (bound : ∀ a, v a ≤ cap) :
    RunsTo (vector out dst p) s (s.set dst (((Codec.nat.vector n).put v) ++ s.reg dst))
      (vectorFee n cap fee) := by
  have tab := tabulate_run (fieldBody_run h hd ho v hv bound) h.order h₉ h.spare
    (by decide) (by decide) (by decide) (by omega)
  let body := (List.ofFn fun a => Codec.nat.put (v a)).flatten
  let u := s.set dst (body ++ s.reg dst)
  have write := header_exec (s := u) (n := n) hd
    (by simp [u,show 6 ≠ dst by omega,h.spare]) (by simp [u,show 7 ≠ dst by omega,h.order])
  have eq : (Codec.nat.vector n).put v = Codec.nat.put n ++ body := by
    change Codec.nat.put (List.ofFn v).length ++ (List.ofFn v).flatMap Codec.nat.put = _
    rw [List.length_ofFn,List.flatMap_def,List.map_ofFn]
    rfl
  have e := tab.seq write.within
  simp only [u,State.set_here,State.set_set] at e
  rw [eq,List.append_assoc]
  exact e

end GI.RAM.GraphControl
