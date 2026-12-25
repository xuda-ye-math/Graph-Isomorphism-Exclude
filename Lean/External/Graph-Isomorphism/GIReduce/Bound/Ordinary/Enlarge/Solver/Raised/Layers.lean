module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Leg

@[expose] public section

/-!
# Direct mixed substitution into the two-stage dialogue

Each remaining job gets a guarded fragment. The guards follow
from the actual adaptive trace, even for arbitrary short answers.
No projected subgroup of the root is required to have trivial top.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

namespace Raised

open GI.Faithful.Inflated

variable {b k : ℕ} {ht : F.Exact} {hd : 5 ≤ d} {go}
    (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ)
    (D : ∀ q : F.Remaining ht hd k, Leg go work calls q)
    (f : R.ShortAnswers c)

def run : R.ShortProgram c u.Reply :=
  (F.layers ht hd A ha fee).substitute (fun q => (D q).body)

def supplied : F.Services ht hd k := fun q => (D q).body.run f

def asked := (F.layers ht hd A ha fee).requests (supplied D f)

def children := (asked A ha fee D f).flatMap (fun q => (D q).visits f)

theorem inside (q : F.Remaining ht hd k) (hq : q ∈ asked A ha fee D f) : q.Inside :=
  F.layers_inside ht hd A ha fee (supplied D f) q hq

theorem valid (hf : ValidShort f (run A ha fee D))
    (hr : ∀ z ∈ children A ha fee D f,
      ValidShort f (go z) → B.Good (B.next x z) ((go z).run f)) :
    u.Good ((run A ha fee D).run f) := by
  unfold ValidShort at hf
  rw [run,Query.requests_substitute] at hf
  rw [run,Query.run_substitute]
  apply F.layers_good
  intro q hq
  exact (D q).valid f (inside A ha fee D f q hq)
    (fun y hy => hf y (List.mem_flatMap.mpr ⟨q,hq,hy⟩))
    (fun z hz => hr z (List.mem_flatMap.mpr ⟨q,hq,hz⟩))

theorem balanced (hl : B.label x = F.taskLabel) (hm : B.mass x = F.taskMass) :
    B.Allowance x (children A ha fee D f) := by
  apply Branch.grouped _ Remaining.allowance Remaining.equations B x (fun q => (D q).visits f)
  · rw [hl]
    intro he
    cases he
  · exact fun q hq => (D q).fourth f (inside A ha fee D f q hq)
  · rw [hm]
    apply (Nat.cast_le.mpr (F.layers_allowance ht hd A ha fee (supplied D f))).trans
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast ((by decide : 2^18 ≤ 2^48).trans GI.CFSG.Scale.ledger_ge))
      (Nat.cast_nonneg _)
  rw [hm]
  apply (Nat.cast_le.mpr (F.layers_equations ht hd A ha fee (supplied D f))).trans
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

end Raised

end GI.Faithful.Ordinary.Frame
