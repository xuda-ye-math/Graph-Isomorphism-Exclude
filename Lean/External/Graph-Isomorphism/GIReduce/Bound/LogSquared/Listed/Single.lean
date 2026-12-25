module

public import GIReduce.Bound.LogSquared.Listed.Price
public import GIReduce.Bound.Ordinary.Linear.Single
public import GIReduce.Bound.Ordinary.Internalize

@[expose] public section

/-!
# One position for the entire remaining quotient

Fold the full wreath action into its permutation cover before the
next chief series. The quotient includes the position group. This
lets the elementary branch compare a single vector, avoiding the
subset search across the old positions.
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra.Transport
variable {d cap : ℕ} (t : TopQuestion d) (K : Cyclic.Block)

open GI.LogSquaredBudget (domain coefficient sum product power)
variable {k j N M a b : ℕ}

def model : Numbered t.points t.points t.Source where
  action := t.faithful
  injective := t.faithful_injective
  gens := Wreath.generators t.q t.J.cover.generators
  generated := Wreath.generators_spec _ t.J.cover.generated
  classBound := GammaHat.of_injective t.faithful t.faithful_injective (GammaHat.perm (by simp))

def rels := Wreath.kerGenerators t.q t.J.cover.relations

theorem ker : listGroup (rels t) = t.target.ker :=
  Wreath.kerGenerators_exact _ _ t.J.cover.project
    (t.J.cover.denominator_generated.trans t.J.cover.ker_project.symm)

def folded : Internal d :=
  (model t).internal t.target (rels t) (ker t) t.classBound t.left t.right t.left_full t.right_full

theorem card : Nat.card (folded t).cover.denote ≤ Nat.card (Wreath t.J.cover.denote (Fin t.q)) :=
  (model t).internal_card _ _ _ _ _ _ _ _

theorem width : t.points + 2 ≤ t.measure^3 := by
  have hm := t.min_measure
  have hp : 1 ≤ t.measure^2 := Nat.one_le_pow _ _ (by omega)
  have hs := Nat.mul_le_mul_left (t.measure^2) hm
  have := t.points_bound
  rw [pow_succ t.measure 2]
  omega

theorem size_folded : (folded t).measure ≤ t.measure^15 :=
  ((model t).internal_length _ _ _ _ _ _ _ _).trans
    ((Nat.pow_le_pow_left (width t) 5).trans_eq (pow_mul t.measure 3 5).symm)

variable (hd : 5 ≤ d)

abbrev single := (folded t).single hd

theorem single_size : (single t hd).measure ≤ t.measure^195 :=
  ((folded t).single_size hd).trans
    ((Nat.pow_le_pow_left (size_folded t) _).trans_eq (pow_mul t.measure 15 13).symm)

def read (r : (single t hd).Reply) : t.Reply :=
  (model t).recover ((folded t).recoverSingle hd r)

theorem good {r : (single t hd).Reply} (hr : (single t hd).Exact r) : t.Good (read t hd r) := by
  have hz := (folded t).recoverSingle_good hd r hr
  refine ⟨(model t).internal_recover _ _ _ _ _ _ _ _ _ hz,?_⟩
  intro z he
  have hl := (model t).internal_short t.target (rels t) (ker t) t.classBound
    t.left t.right t.left_full t.right_full _ hz z he
  exact hl.trans ((Nat.pow_le_pow_left t.points_bound 2).trans_eq (pow_mul _ 2 2).symm)

end GI.LogSquared.Listed
