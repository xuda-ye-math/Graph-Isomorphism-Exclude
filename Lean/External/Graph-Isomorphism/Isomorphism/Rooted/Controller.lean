module

public import Isomorphism.Rooted.Solves
public import Isomorphism.Controller.Services

@[expose] public section

/-!
# A graph controller with no unresolved traversal assumptions

The choice of polynomial majorant is made once for the fixed set
of commands. Neither the degree bound nor the order of the graphs
is a parameter of the resulting program.
-/

noncomputable section

namespace GI.Graph.Rooted

open RAM

variable {deg : ℕ} (hd : 40 ≤ deg)

def coefficient : ℕ := (engine hd).totalFee_bound.choose

def exponent : ℕ := (engine hd).totalFee_bound.choose_spec.choose

theorem body_solves :
    Solves (channel deg hd) (engine hd).body (coefficient hd) (exponent hd) :=
  (engine hd).solves hd (engine hd).totalFee_bound.choose_spec.choose_spec

theorem register : 31 ≤ (channel deg hd).degree :=
  (by decide : 31 ≤ 40).trans hd

def controller : Controller (channel deg hd) :=
  Controller.ofRooted (register hd) (body_solves hd)

theorem controller_prices :
    (controller hd).A = 4865 + coefficient hd ∧
      (controller hd).k = max 8 (exponent hd + 2) :=
  Controller.ofRooted_prices (register hd) (body_solves hd)

/-- This trace includes all local work, the actual input and final answer,
and the lengths of all requests and compressed responses. -/
theorem trace {n : ℕ} {G H : SimpleGraph (Fin n)} {r t : Rows n}
    (hr : Presents r G) (ht : Presents t H)
    {f : StringSolver (internalDegree r t)} (hf : Compressed f) :
    ∃ final work qs answer,
      Block.Eval ((channel deg hd).port f) (controller hd).code
        (State.initial (encodeInput r t)) final work qs ∧
      Correct G H answer ∧ final.reg 1 = (Codec.answer n).put answer ∧
      qs.length ≤ 3*n^2 ∧
      (∀ q ∈ qs, q.payload.encode.length ≤ 409600*(n+2)^12 ∧
        (replyBits q (f q)).length ≤ 409600*(n+2)^12) ∧
      (encodeInput r t).length + work + (final.reg 1).length ≤
        (4865+coefficient hd)*(n+2)^max 8 (exponent hd+2) :=
  Controller.ofRooted_trace (register hd) (body_solves hd) hr ht hf

theorem linked (kernel : StringImplementation (channel deg hd)) {n d : ℕ}
    {G H : SimpleGraph (Fin n)} {input : Bits}
    (hG : DegreeBound G d) (hH : DegreeBound H d) (word : GraphEncoding G H input) :
    Answers (graphProgram (controller hd) kernel) G H input
      (Budget (Controller.publicCoefficient (coefficient hd) kernel.C kernel.a kernel.b) kernel.a
        (Controller.publicExponent (exponent hd) kernel.b) n d) :=
  Controller.ofRooted_link (register hd) (body_solves hd) kernel hG hH word

theorem uniform (kernel : StringImplementation (channel deg hd)) : UniformGI :=
  Controller.uniform_of_rooted (register hd) (body_solves hd) kernel

end GI.Graph.Rooted
