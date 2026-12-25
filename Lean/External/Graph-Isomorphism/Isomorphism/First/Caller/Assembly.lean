module

public import Isomorphism.First.Caller.Rooted
public import Isomorphism.First.Alternative.Candidate.Registered

@[expose] public section

/-!
# End-to-end composition with a residual table caller

The table conversion, the register relocation and the handling of
small recursive entries are fixed components of the public program.
The remaining table and large-entry obligations operate on the
corresponding internal packets.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame

open GI.RAM GI.GraphCost GI.Graph.FirstPlans.Alternative

def program (deg k : ℕ) (graph table : Block) (large : Driver.Code) : Program :=
  let localTable := Program.seq (First.preamble 0 (30+deg))
    (table.link (Candidate.routine k large))
  withEmpty (graph.link (localTable.rename (names deg)))

variable {deg k : ℕ} {M : Strategy} (hd : 40 ≤ deg) (E : Candidate.Expansion k M) (e : ℕ)
    (c : TableCaller (outer deg) (Direct.inner k) M.tables)

def service : PayloadImplementation (Rooted.channel deg hd) :=
  rooted hd (E.payload e (TableCaller.prepend (bank deg) c))

theorem service_program :
    (service hd E e c).program =
      (Program.seq (First.preamble 0 (30+deg))
        (c.code.link (Candidate.routine k E.body))).rename (names deg) := rfl

theorem public_program (controller : Controller (Rooted.channel deg hd)) :
    let I := service hd E e c
    let C := combinedC controller.A I.C I.b * 2^(I.a*5*loglogUp 5) + 9
    let b := combinedExponent controller.k I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (program deg k controller.code c.code E.body)
        G H input (Budget C I.a b n d) :=
  Candidate.include_empty (positive_of_graph_services controller (service hd E e c).toString)

include E e c in
theorem uniform (controller : Controller (Rooted.channel deg hd)) :
    UniformGI :=
  main_of_payload_services controller (service hd E e c)

end GI.Graph.FirstPlans.Frame
