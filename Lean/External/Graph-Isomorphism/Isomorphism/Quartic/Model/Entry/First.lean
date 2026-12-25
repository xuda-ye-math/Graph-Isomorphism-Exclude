module

public import Isomorphism.Quartic.Model.Entry.Source

@[expose] public section

/-!
# Entry on the selected terminal partition

The first copy of the synchronous block uses only the cut constructor.
The conversion program keeps the order of the original calls and pays
for a complete internal presentation at each occurrence.
-/

noncomputable section

namespace GI.Quartic.Large.Entry.Source

open GI.RAM GI.Faithful
open GI.Graph.FirstPlans.Alternative.Promoted
  (prefixSelector ShortCompiler shortCompiler witness substitution_price)
open GI.Quartic.Large.ShortBlock

variable {k : ℕ} {c : Ordinary.Rules} {A : Solvers c}
    (C : Entry.Source k A) (e : ℕ) (layers : Bound.Monomial)

def first : FirstBlock k (firstPlan A e layers) :=
  let P := shortCompiler
  let p := C.b + max 1 C.b * max 1 P.b
  let a := C.A*((P.A+8)*(3+C.A)^(max 1 P.b)+1)
  { code := C.code.substitute (call P k)
    A := a * 17^p
    b := 20*p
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
        (Ordinary.cut_exact t) (.cut hd x hs) t.promote.compact g (N^5)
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
      have h : m ≤ a*(volume N)^p := substitution_price (volume_pos hN) hi hm
      rw [volume,Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc] at h
      exact ⟨m,r,h⟩ }

theorem first_code :
    (C.first e layers).code = C.code.substitute (ShortBlock.call shortCompiler k) := rfl

end GI.Quartic.Large.Entry.Source
