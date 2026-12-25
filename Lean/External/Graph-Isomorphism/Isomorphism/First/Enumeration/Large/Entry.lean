module

public import Isomorphism.First.Enumeration.Large.Exact
public import Isomorphism.First.Enumeration.Projection.Installed
public import Isomorphism.Quartic.Model.Entry.Source
public import Isomorphism.Quartic.Model.Entry.Second

@[expose] public section

/-!
# Entry on the two frame presentations at the enumeration threshold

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

def firstEnumeration : GI.Enumeration.Large.FirstBlock k (firstPlan A e layers) :=
  let P := shortCompiler
  let p := C.b + max 1 C.b * max 1 P.b
  let a := C.A*((P.A+8)*(3+C.A)^(max 1 P.b)+1)
  { code := C.code.substitute (call P k)
    A := a * 17^p
    b := 20*p
    run := by
      intro d hd x hs f hf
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

theorem firstEnumeration_code :
    (C.firstEnumeration e layers).code = C.code.substitute (ShortBlock.call shortCompiler k) := rfl

end GI.Quartic.Large.Entry.Source

namespace GI.Enumeration.Large

open GI.Faithful.Ordinary (Rules)
open GI.Quartic.Large (Solvers Entry firstPlan secondPlan
  first_sized first_correct second_correct)
open GI.Graph.FirstPlans.Alternative.Promoted (prefixSelector)

variable (main : GI.CFSG.Factors) {c : Rules} {k : ℕ} (A : Solvers c)
    (Q : Entry.Replay k A) (e : ℕ) (ha : ∀ d hd, (A d hd).Correct)

/-- Both branches call the same entry program. The cut and whole constructors
supply exactly the evidence required by its two parsing conventions. -/
def byEntry : Algorithm k (structural A e (Exact.layers c.index e) (Exact.projections main c e)) :=
  let layers := Exact.layers c.index e
  let P := Exact.projections main c e
  let hp : ∀ d hd, (P d hd).Correct :=
    fun d hd => Exact.projection_correct main d c.index e hd
  combine (Q.source.firstEnumeration e layers)
    (Q.source.second e layers hp (Exact.topProgram main k c e))
    e (first_sized A e layers) (first_correct A e layers ha) (second_correct A e layers P ha hp)

variable (work : ∀ d hd, Exact.Priced (A d hd))

/-- The physical replay is required only on the two representations which
the graph algorithm actually constructs. -/
def intersectionsOfEntry (b : ℕ) : Table.Intersections k :=
  (byEntry main A Q e ha).intersections b
    (fun d hd => Passes.correct _ hd (Exact.correct hd (prefixSelector.choose hd)
      (A d hd) e (Exact.layers c.index e) (Exact.projections main c e d hd)
      (ha d hd) (Exact.projection_correct main d c.index e hd)))
    (fun d hd => Passes.priced _ hd (Exact.priced hd (prefixSelector.choose hd)
      (A d hd) e (Exact.layers c.index e) (Exact.projections main c e d hd)
      (work d hd) (Exact.projection_correct main d c.index e hd)
      (Exact.projection_priced main d c.index e hd)))

end GI.Enumeration.Large
