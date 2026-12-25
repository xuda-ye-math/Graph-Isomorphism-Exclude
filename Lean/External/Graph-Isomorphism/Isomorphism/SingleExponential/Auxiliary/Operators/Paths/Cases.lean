module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Fail
public import Isomorphism.SingleExponential.Auxiliary.Components.Engine.Detect

@[expose] public section

/-!
# Case split of the path comparison

At the first failing stage either all arrival maps agree or some
ordered pair has two different arrival maps. The answer of the path
comparison is assembled from the answers of these two cases.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

/-- All arrival maps agree at the first failing stage. -/
def StageUniform {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual) (hp : q.goal ≠ Set.univ) : Prop :=
  ∀ x y, (qGuide q hf he).Uniform (qStage q hf he hp).val x y

/-- The answer of the equal-maps case together with its physical reply. -/
structure UniformCase where
  run : ∀ {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual) (hp : q.goal ≠ Set.univ),
    StageUniform q hf he hp → Nonfull q.goal
  physical : ∀ {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]
    (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual) (hp : ∀ i, (q i).goal ≠ Set.univ)
    (hu : ∀ i, StageUniform (q i) (hf i) (he i) (hp i)),
    Known Γ q → Num Γ (fun i => 2 ^ Fintype.card (X i)) →
    Word Γ (fun i => Solvable.reply (q i).u (run (q i) (hf i) (he i) (hp i) (hu i)).answer)

/-- The answer of the unequal-maps case together with its physical rendering. -/
structure NonuniformCase where
  run : ∀ {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (m : ℕ) (hf : q.full) (he : q.individual)
    (hp : q.goal ≠ Set.univ), q.Capacity (m - 1) → q.ambient.1 ≤ m ^ 4 →
    ¬ StageUniform q hf he hp → PathAnswer q m
  physical : ∀ {α : Type} {Γ : Context α} {p m : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]
    (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual) (hp : ∀ i, (q i).goal ≠ Set.univ)
    (cap : ∀ i, (q i).Capacity (m i - 1)) (room : ∀ i, (q i).ambient.1 ≤ m i ^ 4)
    (hu : ∀ i, ¬ StageUniform (q i) (hf i) (he i) (hp i)),
    Known Γ q → Num Γ (fun i => 2 ^ Fintype.card (X i)) →
    PathAnswer.Physical Γ q
      (fun i => run (q i) (m i) (hf i) (he i) (hp i) (cap i) (room i) (hu i))

open scoped Classical in
/-- The path answer assembled from the two cases. -/
def pathAnswer (U : UniformCase) (N : NonuniformCase)
    {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (m : ℕ) (hf : q.full) (he : q.individual)
    (hp : q.goal ≠ Set.univ) (cap : q.Capacity (m - 1)) (room : q.ambient.1 ≤ m ^ 4) :
    PathAnswer q m :=
  if hu : StageUniform q hf he hp then .cut (U.run q hf he hp hu)
  else N.run q m hf he hp cap room hu

section Physical

variable {α : Type} {Γ : Context α} {p m : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}

/-- Observable bit of the case split. -/
theorem stageUniformBit (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (hp : ∀ i, (q i).goal ≠ Set.univ) :
    Num Γ (fun i => bit (StageUniform (q i) (hf i) (he i) (hp i))) :=
  allUniformBit h hf he (fun i => (qStage (q i) (hf i) (he i) (hp i)).val)
    (stageNum h hf he hp)

theorem pathAnswer_physical (U : UniformCase) (N : NonuniformCase)
    (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual) (hp : ∀ i, (q i).goal ≠ Set.univ)
    (cap : ∀ i, (q i).Capacity (m i - 1)) (room : ∀ i, (q i).ambient.1 ≤ m i ^ 4)
    (h : Known Γ q) (hb : Num Γ (fun i => 2 ^ Fintype.card (X i))) :
    PathAnswer.Physical Γ q
      (fun i => pathAnswer U N (q i) (m i) (hf i) (he i) (hp i) (cap i) (room i)) := by
  apply PathAnswer.Physical.branch (fun i => StageUniform (q i) (hf i) (he i) (hp i))
    (stageUniformBit h hf he hp)
  · refine PathAnswer.Physical.congr
      (PathAnswer.Physical.cut (m := fun z => m z.val) _
        (U.physical (fun z : {i // StageUniform (q i) (hf i) (he i) (hp i)} => q z.val)
          (fun z => hf z.val) (fun z => he z.val) (fun z => hp z.val) (fun z => z.property)
          (h.reindex Subtype.val) (hb.reindex Subtype.val))) fun z => ?_
    unfold pathAnswer
    rw [dite_eq_left z.property]
  · refine PathAnswer.Physical.congr
      (N.physical (fun z : {i // ¬ StageUniform (q i) (hf i) (he i) (hp i)} => q z.val)
        (fun z => hf z.val) (fun z => he z.val) (fun z => hp z.val)
        (fun z => cap z.val) (fun z => room z.val) (fun z => z.property)
        (h.reindex Subtype.val) (hb.reindex Subtype.val)) fun z => ?_
    unfold pathAnswer
    rw [dite_eq_right z.property]

end Physical

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part

open GI.RAM.Auxiliary.SingleExponential.Operators.Paths GI.RAM.Formula
open GI.RAM.Auxiliary.SingleExponential.Double

/-- The path comparison assembled from the two cases. -/
noncomputable def pathsWith (U : UniformCase) (N : NonuniformCase) : Part.Paths :=
  fun {w} a h u => pathAnswer U N a.q w.j.dimension u h.individual h.proper (h.capacity a) a.room

theorem pathsWith_renders (U : UniformCase) (N : NonuniformCase) :
    Paths.Renders (pathsWith U N) := by
  intro α Γ w a h u hk hb
  exact pathAnswer_physical U N u (fun i => (h i).individual) (fun i => (h i).proper)
    (fun i => (h i).capacity (a i)) (fun i => (a i).room) hk hb

end GI.RAM.Auxiliary.SingleExponential.Components.Part
