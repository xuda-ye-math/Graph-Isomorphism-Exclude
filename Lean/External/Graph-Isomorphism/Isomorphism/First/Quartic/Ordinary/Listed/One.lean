module

public import Isomorphism.First.Quartic.Ordinary.Listed.Rows
public import Isomorphism.First.Quartic.Projection.Inflation.Listed.Wire
public import GIMachine.First.Quartic.Projection.Inflation.Listed.Model
public import GIReduce.Bound.Quartic.Inflation.Transport.Layer

@[expose] public section

/-!
# A single comparison for the ordinary layer

The recursion has exactly one visit. Its input compression and the
two output compressions still run in their original order. Hence
the formula can return the exact same list of retained generators
even if the incoming correlated coset is incomplete.
-/

namespace GI.Quartic.Large.Linear.Engine.Listed

open GI.Faithful GI.Position GI.Position.Equalizer
open GI.RAM.QuarticProjection.Inflation.Marked
open GI.RAM.QuarticProjection.Listed.Anchor

theorem one {S G : Type} [Group S] [Group G] (w : S →* Wreath G (Fin 1))
    (f : Fin 1 → GeneratorCoset (S × S) → Option (GeneratorCoset (S × S)))
    (test : List (S × S) → S × S → Bool) (z : GeneratorCoset (S × S)) :
    customCompute w f test 1 Finset.univ z =
      ⟨BudgetTest.shorten test (f 0 (compact test z)),1⟩ := by
  have h : (Finset.univ : Finset (Fin 1)).card = 1 := by simp
  rw [customCompute,customStep,ite_eq_right (by omega),dite_eq_left h,
    Subsingleton.elim (Tables.Subset.Domain.single Finset.univ h) 0]
  rfl

variable (x : Sample) (B U : x.Slice) (h : B.group ≤ U.group)

abbrev M := model x.t B U h

abbrev compare (z : (M x B U h).Pair) :=
  leaf x.t B U h (0 : Fin 1) ((M x B U h).compact z)

variable (a : GeneratorCoset (Pairs.Item x)) (ha : x.t.agrees U a)

abbrev start := graph x.t B U h a (show a.solutions ⊆ accepted x.t B U h from fun _ hy => ha _ hy)

def trial :=
  letI := B.eqKernel U h
  Layer.run (x.t.quotient B) (B.passage U h) x.t.faithful x.t.faithful_injective
    (B.listing U h) a (fun _ hy => ha _ hy)

theorem trial_eq :
    trial x B U h a ha =
      let m := M x B U h
      let z := compare x B U h (start x B U h a ha)
      ⟨(m.shorten (m.shorten z)).map (GeneratorCoset.project
        (MarkedGraph.back (accepted x.t B U h))),1⟩ := by
  let := B.eqKernel U h
  let := Fintype.ofList (B.listing U h).points (B.listing U h).full
  let := RAM.QuarticProjection.Wide.subgroup_eq (G := x.t.Source × x.t.Source)
    (accepted x.t B U h)
  let R := marks x.t B U h
  have eq := (M x B U h).member_eq (member R) (member_spec R)
  have inc : a.solutions ⊆ accepted x.t B U h := fun _ hy => ha _ hy
  have e := Layer.Marked.run_eq (x.t.quotient B) (B.passage U h)
    x.t.faithful x.t.faithful_injective (B.listing U h) a inc
  refine e.trans ?_
  dsimp only [compare,RAM.QuarticProjection.Listed.Model.shorten,
    RAM.QuarticProjection.Listed.Model.compact]
  rw [eq]
  erw [one]
  rfl

end GI.Quartic.Large.Linear.Engine.Listed
