module

public import GIReduce.Vector.Affine.Principal.LabelStep
public import GITheory.Algebra.Finite.Solvable.Common
public import GIReduce.Algebra.Finite.Selection.Labels

@[expose] public section

/-!
# Inspecting a normalized commutative algebra

The common kernel argument excludes nilpotents. Frobenius projections
then find a label restriction, a larger field, or certify equality to
the commutant. The action on a field is tested on generator lists.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

open Solvable
open scoped IsMulCommutative

variable {B : Subalgebra (ZMod p) (End (ZMod p) N.V)}
    (h : N.action.Normalizes B) (a : Coordinates (ZMod p) B)

def centralTest : Bool :=
  let _ := decideAutomorphism a
  N.gens.all fun g => decide (N.action.fieldAction h g = 1)

theorem centralTest_iff :
    centralTest h a ↔ B ≤ N.action.intertwiners ⊤ := by
  let _ := decideAutomorphism a
  rw [centralTest,List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro hs
    have hk : listGroup N.gens ≤ (N.action.fieldAction h).ker :=
      (Subgroup.closure_le _).mpr (fun g hg => hs g hg)
    rw [N.generated] at hk
    exact fun T ht => (N.action.intertwiners_iff _ _).mpr
      fun g hg => (N.action.fieldAction_ker h _).mp (hk hg) T ht
  · exact fun ht g _ => (N.action.fieldAction_ker h _).mpr
      fun T hT => (N.action.intertwiners_iff _ _).mp (ht hT) g (Subgroup.mem_top _)

variable [IsMulCommutative B]

include h in
theorem normalized_reduced (hs : N.action.Simple) (hn : 0 < N.dimension) : IsReduced B := by
  have := N.dimension_pos_iff.mp hn
  by_contra hr
  exact (hs (common B p) (fun g => (common_stable B p N.action h g).le)).elim
    (common_nonzero B p) (common_proper B p hr)

variable [DecidableEq P]

inductive Inspection (N : Frame.{0,0} p P d) (B : Subalgebra (ZMod p) (End (ZMod p) N.V)) where
  | restrict (r : N.StrictRestriction)
  | equal (h : B = N.action.intertwiners ⊤)

def inspectCenter (hle : N.action.intertwiners ⊤ ≤ B) (hs : N.action.Simple)
    (hn : 0 < N.dimension) : N.Inspection B := by
  let _ := a.decEq
  have := N.dimension_pos_iff.mp hn
  have : Finite (End (ZMod p) N.V) := Finite.of_injective
    (fun T : End (ZMod p) N.V => (T : N.V → N.V)) LinearMap.coe_injective
  have := normalized_reduced h hs hn
  let _ := labelType a
  by_cases hm : Fintype.card (Label B) ≤ 1
  · have := Fintype.card_le_one_iff_subsingleton.mp hm
    have : IsDomain B := domain_of_unique
    by_cases hc : centralTest h a
    · exact .equal (le_antisymm ((centralTest_iff h a).mp hc) hle)
    · have hlt := lt_of_le_not_ge hle (mt (centralTest_iff h a).mpr hc)
      exact .restrict (fieldStep h (Finite.isField_of_domain B) hlt hs hn a)
  · have := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_not_ge hm)
    have he : labels a ≠ [] := by
      obtain ⟨b⟩ := (inferInstance : Nonempty (Label B))
      intro e
      have hb := labels_full a b
      rw [e] at hb
      exact List.not_mem_nil hb
    exact .restrict (labelStep h ((labels a).head he) hle hs hn)

end GI.Vector.Affine.Frame
