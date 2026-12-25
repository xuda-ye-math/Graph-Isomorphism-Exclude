module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Stage

@[expose] public section

/-!
# The first failing stage

Decide the stage test of the breadth-first guide in RAM and locate the
first stage at which it fails.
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

/-- The stage test, with the signed letters enumerated by position. -/
theorem test_iff {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] {N : Network F G I C} (D : N.Guide)
    (l : List G) (n : ℕ) :
    D.Test l n ↔ (∀ x y, D.Uniform n x y) ∧ D.Equal n true 1 ∧
      ∀ k : Fin l.length, D.Equal n false (l.get k) ∧ D.Equal n false (l.get k)⁻¹ := by
  unfold Network.Guide.Test
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro H k
    refine ⟨H _ ?_, H _ ?_⟩
    · exact List.mem_append_left _ (List.get_mem l k)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.get_mem l k, rfl⟩)
  · intro H g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨k, rfl⟩ := List.get_of_mem hg
      exact (H k).1
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      obtain ⟨k, rfl⟩ := List.get_of_mem hg'
      exact (H k).2

section Stage

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]

/-- Observable bit for the stage test. -/
theorem testBit (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n) :
    Num Γ (fun i => bit ((qGuide (q i) (hf i) (he i)).Test (q i).gens (n i))) := by
  have hone : Scan.Table Γ (fun i => (q i).u 1) :=
    (Scan.Table.identity h.degree).congr fun i =>
      congrArg _ (map_one (q i).u).symm
  have hk := Atom.Probe.count (l := fun i => (q i).gens) (f := fun i => (q i).u) h.labels
  have hg := Atom.Probe.entries (l := fun i => (q i).gens) (f := fun i => (q i).u)
    h.labels h.degree
  have hΔ : Known (Γ.bindFin fun i => (q i).gens.length) (fun z => q z.1) :=
    h.weaken (Δ := Γ.bindFin fun i => (q i).gens.length) (e := fun z => z.1)
      ⟨some, fun _ _ => rfl⟩
  have hgi : Scan.Table (Γ.bindFin fun i => (q i).gens.length)
      (fun z => (q z.1).u ((q z.1).gens.get z.2)⁻¹) :=
    (hg.inv (h.degree.liftFin _)).congr fun z =>
      congrArg _ (map_inv (q z.1).u ((q z.1).gens.get z.2)).symm
  have b1 := equalBit (Γ := Γ.bindFin fun i => (q i).gens.length) (q := fun z => q z.1)
    hΔ (fun z => hf z.1) (fun z => he z.1) (fun z => n z.1) (hn.liftFin _) false
    (fun z => (q z.1).gens.get z.2) hg
  have b2 := equalBit (Γ := Γ.bindFin fun i => (q i).gens.length) (q := fun z => q z.1)
    hΔ (fun z => hf z.1) (fun z => he z.1) (fun z => n z.1) (hn.liftFin _) false
    (fun z => ((q z.1).gens.get z.2)⁻¹) hgi
  have ball := allFin (Γ := Γ) (k := fun i => (q i).gens.length)
    (P := fun i k => (qGuide (q i) (hf i) (he i)).Equal (n i) false ((q i).gens.get k) ∧
      (qGuide (q i) (hf i) (he i)).Equal (n i) false ((q i).gens.get k)⁻¹) hk (bit_and b1 b2)
  refine (bit_and (allUniformBit h hf he n hn)
    (bit_and (equalBit h hf he n hn true (fun _ => 1) hone) ball)).congr fun i => ?_
  exact congrArg bit (propext (test_iff (qGuide (q i) (hf i) (he i)) (q i).gens (n i)).symm)

end Stage

/-- The first stage at which the test of the breadth-first guide fails. -/
def qStage {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual) (hp : q.goal ≠ Set.univ) :
    Fin (qVCount q) :=
  have : Finite G := Finite.of_injective q.π q.inj
  failStage q.aBasis.2 q.bBasis.2 hf (q.witnesses he) q.top hp

section StageFacts

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual) (hp : q.goal ≠ Set.univ)

theorem qStage_failed : ¬ (qGuide q hf he).Test q.gens (qStage q hf he hp).val :=
  have : Finite G := Finite.of_injective q.π q.inj
  failStage_failed q.aBasis.2 q.bBasis.2 hf (q.witnesses he) q.top hp

theorem qStage_before (k : ℕ) (hk : k < (qStage q hf he hp).val) :
    (qGuide q hf he).Test q.gens k :=
  have : Finite G := Finite.of_injective q.π q.inj
  failStage_before q.aBasis.2 q.bBasis.2 hf (q.witnesses he) q.top hp k hk

theorem qStage_coherent : (qNet q hf he).Coherent (qStage q hf he hp).val :=
  have : Finite G := Finite.of_injective q.π q.inj
  failStage_coherent q.aBasis.2 q.bBasis.2 hf (q.witnesses he) q.top hp

end StageFacts

section StageNum

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]

/-- The first failing stage is displayed. -/
theorem stageNum (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (hp : ∀ i, (q i).goal ≠ Set.univ) :
    Num Γ (fun i => (qStage (q i) (hf i) (he i) (hp i)).val) := by
  have hV : Num Γ (fun i => qVCount (q i)) := vertexCountNum h
  have hΔ : Known (Γ.bindFin fun i => qVCount (q i)) (fun z => q z.1) :=
    h.weaken (Δ := Γ.bindFin fun i => qVCount (q i)) (e := fun z => z.1)
      ⟨some, fun _ _ => rfl⟩
  have hb := bit_not (testBit (Γ := Γ.bindFin fun i => qVCount (q i)) (q := fun z => q z.1)
    hΔ (fun z => hf z.1) (fun z => he z.1) (fun z => z.2.val)
    (Num.finIndex Γ fun i => qVCount (q i)))
  exact firstFin (Γ := Γ) (n := fun i => qVCount (q i))
    (p := fun i j => ¬ (qGuide (q i) (hf i) (he i)).Test (q i).gens j.val) hV hb
    (fun i => qStage (q i) (hf i) (he i) (hp i))
    (fun i => qStage_failed (q i) (hf i) (he i) (hp i))
    (fun i j hj => not_not.mpr (qStage_before (q i) (hf i) (he i) (hp i) j.val hj))

end StageNum

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths
