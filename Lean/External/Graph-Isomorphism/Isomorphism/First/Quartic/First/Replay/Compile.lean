module

public import Isomorphism.First.Quartic.First.Replay.Loop
public import Isomorphism.First.Quartic.First.Compile

@[expose] public section

/-!
# A fixed source block from one stateless computation

The run executes one initial turn and exactly one further turn per
request. Every prefix, including a repeated question, is charged at the
full replay bound. The transcript has at most quadratic size in the
input, local work, number of requests and largest actual answer.
-/

noncomputable section

namespace GI.Quartic.Large.Replay

open GI.RAM GI.Faithful
open GI.Graph.FirstPlans.Alternative.Candidate (buffer)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)
open GI.Graph.FirstPlans.Alternative.Promoted (held held_clean)

def block (k : ℕ) (P : Program) : Block :=
  .seq (.basic (.seq (.op (.push 0 false)) (turn k P)))
    (.seq (loop k P) (.basic (.seq (.op (.pop 0)) (release (buffer k).saved))))

theorem room {n d x cost count L tail : ℕ} :
    2+d+cost+(x+1)+count*(2*L+2) ≤ 4*(n+2+d+x+cost+count+L+tail)^2 := by
  let T := n+2+d+x+cost+count+L+tail
  have h₁ : T ≤ T^2 := Nat.le_self_pow (by decide) _
  have h₂ : count*(2*L+2) ≤ 2*T^2 := by
    rw [Nat.pow_two,← Nat.mul_assoc,Nat.mul_comm 2 T,Nat.mul_assoc]
    exact Nat.mul_le_mul (by unfold T; omega) (by unfold T; omega)
  unfold T at *
  omega

variable {c : Ordinary.Rules} {S : Solvers c} {k : ℕ} (R : Replay k S)

def coefficient := (R.A+200)*4^R.power

def exponent := 2*R.power+1

theorem price {m n t : ℕ} (hn : n+1 ≤ t) (h : m ≤ (n+1)*R.fee (4*t^2)) :
    m ≤ R.coefficient*t^R.exponent := by
  apply h.trans
  apply (Nat.mul_le_mul_right _ hn).trans
  rw [fee,coefficient,exponent,Nat.pow_succ t (2*R.power),Nat.mul_pow,← Nat.pow_mul]
  rw [Nat.mul_comm t,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]

def shortBlock : ShortBlock k S where
  code := block k R.code
  A := R.coefficient
  b := R.exponent
  run := by
    intro d hd n j F he hc f L q hf hl w
    let T := n+2+d+(shortWord F).length+q.localCost f+(q.requests f).length+L+w.length
    let M := 4*T^2
    let v := start F
    let C := shortChannel k n F f
    have h : Reached f q v q := .initial
    have hm : 2+d+q.localCost f+v.length+(q.requests f).length*(2*L+2) ≤ M := by
      rw [show v.length = (shortWord F).length + 1 from rfl]
      exact room
    have enter := Eval.basic (C := C)
      ((push_run n (shortWord F) w false).seq (R.turn_run hd he hc f hf n w v q h))
      (fun a => held_clean a _ _ _)
    obtain ⟨m,u,body,hb,hu⟩ := R.loop_run hd he hc f hf n w L M v q h hl hm
    let out := j.encodeReply (q.run f)
    have exit := Eval.basic (C := C)
      ((pop_run n out (record u w) false).seq (release_run n u w out))
      (fun a => held_clean a _ _ _)
    have run := enter.seq (body.seq exit)
    rw [List.nil_append,List.append_nil] at run
    refine ⟨_,run,?_⟩
    apply R.price (n := (q.requests f).length) (t := T) (by unfold T; omega)
    have hfee := R.fee_le (M := M) (x := 60+30*v.length+18*u.length)
      (y := 2+d+q.localCost f+v.length) (by omega) (by omega) (by omega)
    rw [Nat.succ_mul _ (R.fee (4*T^2))]
    unfold q M at *
    omega

theorem first_code (e : ℕ) (layers : Bound.Monomial) :
    (R.shortBlock.first e layers).code =
      (block k R.code).substitute (ShortBlock.call
        GI.Graph.FirstPlans.Alternative.Promoted.shortCompiler k) := rfl

end GI.Quartic.Large.Replay
