module

public import GIReduce.Bound.Ordinary.Diagonal.Service
public import GITheory.Bound.Diagonal.Simple

@[expose] public section

/-!
# The simple-image diagonal solver

Pair correlations are unrestricted. A trivial or nonabelian simple
image on each side of each row guarantees that the sifting test
succeeds. Only the stated size and class conditions remain.
-/

namespace GI.Faithful.Linked.Paired

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} (x : Paired d m s k n G Q)
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}

theorem test_exact : x.test = true ↔ x.B.sides.FullClasses :=
  x.test_iff.trans (x.sides.S.canonical_independent _ x.sides.detects x.sides.onto)

theorem test_simple (h : x.B.sides.SimpleRows) : x.test = true :=
  x.test_exact.mpr (x.B.sides.simple_full h)

variable [DecidableEq G] (T : Tables.Reduction r d) (H : x.Limits F c r p a)
    (h : x.B.sides.SimpleRows) (u v : Perm n) (f : ∀ y : F.Request c, y.val.Reply)

def solveSimple := x.solve T H (x.test_simple h) u v

theorem solved_simple (hd : 5 ≤ d) (ht : T.Correct) (hp : T.Priced) :
    let q := x.solveSimple T H h u v
    ((∀ y ∈ q.requests f, y.val.Good (f y)) →
      values (q.run f) = {g | ∀ i y, x.incidence i y = true →
        u ((x.B.side 0).act y g) = v ((x.B.side 1).act y g)}) ∧
    Tables.Compact m (q.run f) ∧
    q.localCost f ≤ (work r p).eval (Scales.mk d).F j.measure ∧
    (q.requests f).length ≤ (Input.linkedCalls r p).eval (Scales.mk d).P j.measure := by
  refine ⟨?_,x.short T H (x.test_simple h) u v f,x.priced T H _ u v f hd hp⟩
  intro hf
  apply (x.exact_answer T H (x.test_simple h) u v f ht hp hf).trans
  simp only [Twin.equalizer,x.incidence_eq]

end GI.Faithful.Linked.Paired
