module

public import Isomorphism.First.Quartic.First.Charge

@[expose] public section

/-!
# Compiling the first ordinary pass

Start the common source block with an empty saved word. Replace each
short call with a fixed header reader, the numbering and compression
program and one internal call. Substitution preserves the ordered log,
including repetitions, and its cost is polynomial in the first plan's
local charge and the parent size.
-/

noncomputable section

namespace GI.Quartic.Large.ShortBlock

open GI.RAM GI.Faithful
open GI.Graph.FirstPlans.Alternative.Promoted
  (prefixSelector ShortCompiler shortCompiler witness)

variable {k : ℕ} {c : Ordinary.Rules} {A : Solvers c}
    (C : ShortBlock k A) (P : ShortCompiler) (e : ℕ) (layers : Bound.Monomial)

/-- The same substitution works for any certified packet compiler. -/
def firstWith : FirstBlock k (firstPlan A e layers) where
  code := C.code.substitute (call P k)
  A := C.factor P * 17^(C.power P)
  b := 20*C.power P
  run := by
    intro d hd x hs _ f hf
    let t := prefixSelector.choose hd x hs
    let g := cutAnswers hd e layers t hs.le f
    let q := cutTask A hd t
    let N := x.degree+2+d+(Exact.firstBody hd (A d hd) e layers t hs.le).localCost f
    have degree : x.degree+2 ≤ N := by unfold N; omega
    have hN : 0 < N := by omega
    have replies : ∀ z ∈ q.requests g, (z.val.wireReply (g z)).length ≤ N^5 := by
      intro z hz
      exact (cut_price A hd e layers t hs.le f hf z hz).trans
        (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
    obtain ⟨n,run,hn⟩ := C.run d hd x.degree t.promote.toInternal t.frame
      (Ordinary.cut_exact t) t.promote.compact g (N^5)
      (cut_good hd e layers t hs.le f hf) replies []
    rw [held_empty,held_empty] at run
    have hcost : q.localCost g+(q.requests g).length ≤
        (Exact.firstBody hd (A d hd) e layers t hs.le).localCost f :=
      cut_charge A hd e layers t hs.le f
    have ha : x.degree+2+d+(shortWord t.frame).length+q.localCost g+
        (q.requests g).length+N^5+([] : Bits).length ≤ volume N := by
      have h := (room t degree).1
      rw [List.length_nil]
      unfold N at *
      omega
    have hi : n ≤ C.A*(volume N)^C.b :=
      hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
    let log := fun z => (Exact.convert hd e layers t hs.le z).requests f
    obtain ⟨m,r,hm⟩ := run.substitute (D := firstChannel k x f) (sub := call P k)
      (B := (P.A+8)*(3*volume N+n)^(max 1 P.b)) rfl (witness k d) log (by
        intro z hz w _
        have hu := question_bound (t := t) (f := g) run degree replies z hz
        have hv := volume_pos hN
        exact ⟨_,step P hd e layers t hs.le f z w,ticks_bound P (by omega) hu⟩)
    dsimp only
    rw [firstPlan,Exact.firstBody,Query.run_substitute,Query.requests_substitute]
    exact ⟨m,r,C.price P hN hi hm⟩

def first : FirstBlock k (firstPlan A e layers) := C.firstWith shortCompiler e layers

theorem first_code :
    (C.first e layers).code = C.code.substitute (.seq (.basic (skipUnary 0)) (shortCompiler.call k)) :=
  rfl

end GI.Quartic.Large.ShortBlock
