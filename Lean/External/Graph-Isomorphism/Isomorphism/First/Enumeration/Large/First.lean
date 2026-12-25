module

public import Isomorphism.First.Enumeration.Large.Combine
public import Isomorphism.First.Quartic.First.Compile

@[expose] public section

/-!
# The first pass on every nontrivial terminal split

Run the ordinary block with the same input and saved word. It needs no
degree threshold. The synchronous call replaces each returned short
question by its compact intermediate presentation.
-/

noncomputable section

namespace GI.Enumeration.Large

open GI.RAM GI.Faithful
open GI.Quartic.Large (Solvers ShortBlock firstPlan cutAnswers cutTask
  cut_price cut_good cut_charge firstChannel shortWord)
open GI.Quartic.Large.ShortBlock (call held_empty room volume question_bound
  volume_pos step ticks_bound)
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
    intro d hd x hs f hf
    let t := prefixSelector.choose hd x hs
    let g := cutAnswers hd e layers t hs.le f
    let q := cutTask A hd t
    let N := x.degree+2+d+(Quartic.Exact.firstBody hd (A d hd) e layers t hs.le).localCost f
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
        (Quartic.Exact.firstBody hd (A d hd) e layers t hs.le).localCost f :=
      cut_charge A hd e layers t hs.le f
    have ha : x.degree+2+d+(shortWord t.frame).length+q.localCost g+
        (q.requests g).length+N^5+([] : Bits).length ≤ volume N := by
      have h := (room t degree).1
      rw [List.length_nil]
      unfold N at *
      omega
    have hi : n ≤ C.A*(volume N)^C.b :=
      hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
    let log := fun z => (Quartic.Exact.convert hd e layers t hs.le z).requests f
    obtain ⟨m,r,hm⟩ := run.substitute (D := firstChannel k x f) (sub := call P k)
      (B := (P.A+8)*(3*volume N+n)^(max 1 P.b)) rfl (witness k d) log (by
        intro z hz w _
        have hu := question_bound (t := t) (f := g) run degree replies z hz
        have hv := volume_pos hN
        exact ⟨_,step P hd e layers t hs.le f z w,ticks_bound P (by omega) hu⟩)
    dsimp only
    rw [firstPlan,Quartic.Exact.firstBody,Query.run_substitute,Query.requests_substitute]
    exact ⟨m,r,C.price P hN hi hm⟩

def first : FirstBlock k (firstPlan A e layers) := firstWith C shortCompiler e layers

theorem first_code :
    (first C e layers).code = C.code.substitute (.seq (.basic (skipUnary 0)) (shortCompiler.call k)) :=
  rfl

end GI.Enumeration.Large
