module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Alternative.Candidate.Expansion
public import Isomorphism.First.Alternative.Direct.Registered

@[expose] public section

/-!
# A registered graph program with compiled candidate routing

Only the three supplied code blocks and the private register count
determine the final syntax tree. The parameters of the logical
strategy are used for proofs and prices.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Alternative.Candidate

open GI.RAM GI.Graph.FirstPlans.Alternative.Direct GI.GraphCost

def routine (k : ℕ) (B : Driver.Code) : Program :=
  Driver.program registers (Direct.dispatch k ((buffer k).compile (resolved k B)))

def program (k : ℕ) (graph table : Block) (B : Driver.Code) : Program :=
  withEmpty (graph.link (table.link (routine k B)))

/-- Keep the actual program explicit when absorbing the order-zero wrapper. -/
theorem include_empty {P : Program} {C a b : ℕ} (h : OnPositiveRows P C a b)
    (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits)
    (hG : DegreeBound G d) (hH : DegreeBound H d) (hw : GraphEncoding G H input) :
    GI.Answers (withEmpty P) G H input (Budget (C * 2^(a*5*loglogUp 5) + 9) a b n d) := by
  obtain ⟨r,s,hr,hs,rfl⟩ := hw
  apply answers_iff.mpr
  have hb := budget_add_constant (C * 2^(a*5*loglogUp 5)) 9 a b n d
  cases n with
  | zero =>
    exact ⟨_,correct_empty G H,(empty_run P r s).mono ((Nat.le_add_left _ _).trans hb)⟩
  | succ n =>
    have hd := (actualDegree_le_iff hr hs d).mpr ⟨hG,hH⟩
    obtain ⟨ans,ok,run⟩ := h _ G H r s (Nat.succ_pos n) hr hs
    exact ⟨ans,ok,(positive_run P r s (Nat.succ_pos n) run).mono
      ((Nat.add_le_add (budget_internal hd) (show 1 ≤ 9 by decide)).trans hb)⟩

namespace Expansion

variable {k : ℕ} {M : Strategy} (E : Expansion k M) (e : ℕ)
    {ctx : Interface} (caller : Caller ctx (inner k) M.tables)

def payload : PayloadImplementation ctx := Direct.linked M e caller (E.large e)

theorem payload_program : (E.payload e caller).program = caller.code.link (routine k E.body) := rfl

theorem payload_price :
    let a := coefficient k E.A
    let b := (120+E.b) + (120+E.b)
    let t := max caller.k (max 120 b + 1 + 8 * M.params.branch + 1)
    let w := work M.rates (intersectionWork M e)
    let I := E.payload e caller
    I.C = (caller.A + (206 + (33*a+20)*a + RAM.Window.directFactor (3+k) + 11)) * 3^t ∧
      I.a = (w.param+1)*t ∧ I.b = (4*w.size+1)*t :=
  Direct.linked_price M e caller (E.large e)

theorem public_program (controller : Controller ctx) :
    let I := E.payload e caller
    let C := combinedC controller.A I.C I.b * 2^(I.a*5*loglogUp 5) + 9
    let b := combinedExponent controller.k I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (program k controller.code caller.code E.body) G H input (Budget C I.a b n d) :=
  include_empty (positive_of_graph_services controller (E.payload e caller).toString)

end Expansion

end GI.Graph.FirstPlans.Alternative.Candidate

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans

theorem main_of_models_and_candidateStack (c : Ordinary.Rules) (r : Rates)
    (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {ctx : Graph.Interface} {k : ℕ} (controller : Graph.Controller ctx)
    (caller : Caller ctx (Alternative.Direct.inner k) (frameTables r h))
    (E : Alternative.Candidate.Expansion k (registeredStrategy c r h ordinary correct priced)) :
    UniformGI :=
  main_of_models_and_largeStack c r h ordinary correct priced controller caller (E.large r.operation)

end GI
