module

public import Equivalence.Coverage

@[expose] public section

/-!
# Simple-root coordinates for the exceptional groups

AxiomMath builds the roots by closing the coordinate vectors under simple
reflections. The graph library works with a based integral root pairing.
The two Cartan conventions are transposes. Once this is accounted for,
induction by simple reflections identifies the two root sets in both
directions, with no enumeration of the roots.
-/

noncomputable section

namespace GI.Equivalence

open RootPairing
open _root_.CFSG.Blueprint.Chevalley

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {τ : Tag}

/-- An ordering of the simple roots compatible with the upstream reflections. -/
structure Numbering (τ : Tag) (b : P.Base) where
  node : Fin τ.rank ≃ b.support
  cartan : ∀ i j, b.cartanMatrix (node i) (node j) = τ.cartan j i

namespace Numbering

variable (d : Numbering τ b)

/-- Evaluate the integral coordinates in the root lattice. -/
def eval : (Fin τ.rank → ℤ) →ₗ[ℤ] M where
  toFun v := ∑ i, v i • P.root (d.node i)
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' z v := by simp [Finset.smul_sum, mul_smul]

theorem eval_injective : Function.Injective d.eval := by
  have h : LinearIndependent ℤ (fun i => P.root (d.node i)) :=
    b.linearIndepOn_root.comp d.node d.node.injective
  rw [injective_iff_map_eq_zero]
  intro v hv
  exact funext (Fintype.linearIndependent_iff.mp h v hv)

@[simp] theorem eval_single (i : Fin τ.rank) : d.eval (Pi.single i 1) = P.root (d.node i) := by
  change ∑ j, (Pi.single i 1 : Fin τ.rank → ℤ) j • P.root (d.node j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

theorem eval_pairing (v : Fin τ.rank → ℤ) (i : Fin τ.rank) :
    P.toLinearMap (d.eval v) (P.coroot (d.node i)) = ∑ j, τ.cartan i j * v j := by
  change P.toLinearMap (∑ j, v j • P.root (d.node j)) _ = _
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : P.toLinearMap (P.root (d.node j)) (P.coroot (d.node i)) = τ.cartan i j :=
    (P.algebraMap_pairingIn ℤ (d.node j) (d.node i)).symm.trans (d.cartan j i)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, he, mul_comm]

theorem eval_reflect {v : Fin τ.rank → ℤ} {j : ι} (h : d.eval v = P.root j)
    (i : Fin τ.rank) : d.eval (reflect τ i v) = P.root (P.reflectionPerm (d.node i) j) := by
  rw [reflect, map_sub, map_smul, d.eval_single, ← d.eval_pairing, h, P.reflectionPerm_root]

theorem root_of_coordinates {v : Fin τ.rank → ℤ} (h : IsRoot τ v) :
    d.eval v ∈ Set.range P.root := by
  induction h with
  | basis i => exact ⟨_, (d.eval_single i).symm⟩
  | reflect i _ ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨_, (d.eval_reflect hj.symm i).symm⟩

variable [Finite ι] [P.IsReduced]

theorem coordinates_of_root (j : ι) : ∃ v, IsRoot τ v ∧ d.eval v = P.root j := by
  refine b.induction_simple_reflect j (p := fun k => ∃ v, IsRoot τ v ∧ d.eval v = P.root k) ?_ ?_
  · intro k hk
    obtain ⟨i, hi⟩ := d.node.surjective ⟨k, hk⟩
    exact ⟨_, .basis i, (d.eval_single i).trans (congrArg (fun s => P.root s.val) hi)⟩
  · rintro k l ⟨v, hv, hk⟩ hl
    obtain ⟨i, hi⟩ := d.node.surjective ⟨l, hl⟩
    exact ⟨_, .reflect i hv, by simpa only [hi] using d.eval_reflect hk i⟩

theorem mem_range_iff (v : Fin τ.rank → ℤ) : d.eval v ∈ Set.range P.root ↔ IsRoot τ v := by
  refine ⟨?_, d.root_of_coordinates⟩
  rintro ⟨j, hj⟩
  obtain ⟨w, hw, he⟩ := d.coordinates_of_root j
  exact d.eval_injective (he.trans hj) ▸ hw

def coord (j : ι) := (d.coordinates_of_root j).choose

theorem isRoot (j : ι) : IsRoot τ (d.coord j) := (d.coordinates_of_root j).choose_spec.1

@[simp] theorem eval_coord (j : ι) : d.eval (d.coord j) = P.root j :=
  (d.coordinates_of_root j).choose_spec.2

theorem coord_injective : Function.Injective d.coord :=
  fun _ _ h => P.root.injective (by simpa only [eval_coord] using congrArg d.eval h)

@[simp] theorem coord_node (i : Fin τ.rank) : d.coord (d.node i) = Pi.single i 1 :=
  d.eval_injective (by simp)

@[simp] theorem coord_neg (j : ι) : d.coord (P.reflectionPerm j j) = -d.coord j :=
  d.eval_injective (by simp)

def roots : ι ≃ {v // IsRoot τ v} :=
  Equiv.ofBijective (fun j => ⟨d.coord j, d.isRoot j⟩)
    ⟨fun _ _ h => d.coord_injective (congrArg Subtype.val h), by
      rintro ⟨v, hv⟩
      obtain ⟨j, hj⟩ := d.root_of_coordinates hv
      exact ⟨j, Subtype.ext (d.eval_injective ((d.eval_coord j).trans hj))⟩⟩

/-- The change of labels keeps Cartan directions and root vectors separate. -/
def labels : Geck.Index b ≃ Label τ := Equiv.sumCongr d.node.symm d.roots

end Numbering
end GI.Equivalence
