module

public import GIReduce.Table.First.Base

@[expose] public section

/-!
# A single table run for any valid graph payload

The charge is the tree cost of the table call. Preparation and decoding
are separate bit operations. The eventual machine overhead is polynomial
in the original payload length, the internal degree and this charge.
-/

namespace GI.Tables.Rates

open GI.Bound GI.Faithful

def firstWork (r : Rates) (p : Parameters) : Monomial :=
  (r.tableWork p).substitute ⟨0, 14⟩

end GI.Tables.Rates

namespace GI.Graph.Payload

open GI.Faithful GI.Tables GI.Bound

variable {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)

def headerColumns : Bits :=
  Codec.nat.put w.p ++ (Codec.nat.put w.x ++ (pairCodec w.p w.x).list.put w.body.1)

theorem first_wires :
    w.encode = w.headerColumns ++ (Codec.nat.vector w.x).put w.body.2 ∧
    ((w.firstTable h hf).packet (w.firstBase h hf)).encode =
      w.headerColumns ++ (Packet.matrixCodec w.p w.x).put (w.firstMatrix h hf) := by
  rw [w.first_packet h hf]
  simp only [headerColumns, encode, bodyCodec, Tables.Packet.encode, Tables.Packet.codec,
    Tables.Packet.columnCodec, pairCodec, Codec.pair, List.append_assoc, and_self]

variable {r : Rates} {p : Parameters}

theorem first_budget {W : ℕ}
    (hc : W ≤ (r.tableWork p).eval (Scales.mk d).F
      ((w.firstTable h hf).measure (w.firstBase h hf))) :
    W ≤ Budget 1 (r.firstWork p).param (4 * (r.firstWork p).size) w.encode.length d := by
  apply w.to_budget (a := r.firstWork p)
  apply hc.trans
  rw [Rates.firstWork, Monomial.substitute_eval]
  apply Monomial.mono_size
  change _ ≤ (Scales.mk d).F ^ 0 * w.size ^ 14
  rw [Nat.pow_zero, Nat.one_mul]
  exact w.first_size h hf

variable (T : Reduction r d) (S : Services p d)

def firstRun : Result (Tables.Answer w.baseGroup) :=
  T.solve S (w.firstBase h hf) (w.firstTable h hf)

theorem firstRun_correct (ht : T.Correct) (hc : S.Correct) :
    listGroup (w.ambient (w.firstRun h hf T S).answer) = w.answer ∧
      (w.ambient (w.firstRun h hf T S).answer).length ≤ w.p * w.p :=
  w.first_correct h hf (T.solve_correct S (w.firstBase h hf) (w.firstTable h hf) ht hc)

theorem firstRun_cost (hd : 5 ≤ d) (ht : T.Priced) (hc : S.Correct) (hp : S.Priced) :
    (w.firstRun h hf T S).tree.cost ≤
      Budget 1 (r.firstWork p).param (4 * (r.firstWork p).size) w.encode.length d :=
  w.first_budget h hf (T.solve_cost S (w.firstBase h hf) (w.firstTable h hf) hd ht hc hp)

end GI.Graph.Payload
