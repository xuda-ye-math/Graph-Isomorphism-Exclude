module

public import Equivalence.Ree.Frame

@[expose] public section

/-!
# Reading the certified strings

The indices in these tests belong to the upstream root certificate.
Testing a row checks its direction, distance and all its predecessors.
The last case occurs only in type G₂.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag

variable {τ : Tag} {K : Type} [Field K] (i : Fin τ.rank) (a : K) (v : RootModule τ K)
  (k l m : ℕ)

/-- Neither end of the simple axis is an ordinary root-string row. -/
def regular (τ : Tag) (i : Fin τ.rank) (k p : ℕ) : Prop :=
  k < τ.rootCertificate.roots.length ∧ RootWalk.downAt τ k i = p ∧
  (∃ j, τ.rootCertificate.root k j ≠ (Pi.single i 1 : Fin τ.rank → ℤ) j) ∧
  (∃ j, τ.rootCertificate.root k j ≠ -(Pi.single i 1 : Fin τ.rank → ℤ) j)

instance (p : ℕ) : Decidable (regular τ i k p) := by unfold regular; infer_instance

theorem certified_row (p : ℕ) (hk : regular τ i k p) :
    atRoot (xOp τ K i a v) k =
      ∑ r ∈ Finset.range 4, (p.choose r : K) * a ^ r *
        rootAt v (τ.rootCertificate.root k - (r : ℤ) • Pi.single i 1) := by
  rcases hk with ⟨hk, hd, ⟨u, hu⟩, ⟨w, hw⟩⟩
  exact string_row (numbering τ) i a v _ (RootWalk.isRoot_rootCertificate_root hk)
    (fun h => hu (congrFun h u)) (fun h => hw (congrFun h w)) p
    ((RootWalk.stringDown_rootCertificate_root hk i).trans hd)

theorem edge_zero (hk : regular τ i k 0) :
    atRoot (xOp τ K i a v) k = atRoot v k := by
  rw [certified_row _ _ _ _ 0 hk]
  simp [Finset.sum_range_succ, atRoot]

theorem edge_one (hk : regular τ i k 1)
    (hl : ∀ j, τ.rootCertificate.root k j - (Pi.single i 1 : Fin τ.rank → ℤ) j = τ.rootCertificate.root l j) :
    atRoot (xOp τ K i a v) k = atRoot v k + a * atRoot v l := by
  have he : τ.rootCertificate.root k - Pi.single i 1 = τ.rootCertificate.root l := funext hl
  rw [certified_row _ _ _ _ 1 hk]
  simp [Finset.sum_range_succ, atRoot, he, show Nat.choose 1 3 = 0 by decide]

theorem edge_two (hk : regular τ i k 2)
    (hl : ∀ j, τ.rootCertificate.root k j - (Pi.single i 1 : Fin τ.rank → ℤ) j = τ.rootCertificate.root l j)
    (hm : ∀ j, τ.rootCertificate.root l j - (Pi.single i 1 : Fin τ.rank → ℤ) j = τ.rootCertificate.root m j) :
    atRoot (xOp τ K i a v) k =
      atRoot v k + 2 * a * atRoot v l + a ^ 2 * atRoot v m := by
  have he : τ.rootCertificate.root k - Pi.single i 1 = τ.rootCertificate.root l := funext hl
  have hf : τ.rootCertificate.root l - Pi.single i 1 = τ.rootCertificate.root m := funext hm
  rw [certified_row _ _ _ _ 2 hk]
  simp [Finset.sum_range_succ, atRoot, two_mul, ← sub_sub, he, hf]

theorem edge_neg (hk : ∀ j, τ.rootCertificate.root k j = -(Pi.single i 1 : Fin τ.rank → ℤ) j) :
    atRoot (xOp τ K i a v) k = atRoot v k := by
  have he : τ.rootCertificate.root k = -Pi.single i 1 := funext hk
  rw [atRoot, atRoot, he, opposite_row (numbering τ)]

theorem edge_pos (hk : ∀ j, τ.rootCertificate.root k j = (Pi.single i 1 : Fin τ.rank → ℤ) j)
    (hl : ∀ j, τ.rootCertificate.root l j = -(Pi.single i 1 : Fin τ.rank → ℤ) j) :
    atRoot (xOp τ K i a v) k =
      atRoot v k + a * (∑ j, ((τ.cartan j i).natAbs : K) * cartanAt v j) +
      a ^ 2 * atRoot v l := by
  have he : τ.rootCertificate.root k = Pi.single i 1 := funext hk
  have hf : τ.rootCertificate.root l = -Pi.single i 1 := funext hl
  simp only [atRoot, he, hf, simple_row (numbering τ)]

theorem edge_node (hl : ∀ j, τ.rootCertificate.root l j = -(Pi.single i 1 : Fin τ.rank → ℤ) j) :
    cartanAt (xOp τ K i a v) i = cartanAt v i + a * atRoot v l := by
  have he : τ.rootCertificate.root l = -Pi.single i 1 := funext hl
  rw [cartan_row (numbering τ), ite_eq_left rfl, atRoot, he]

theorem edge_other (j : Fin τ.rank) (hne : j ≠ i) :
    cartanAt (xOp τ K i a v) j = cartanAt v j := by
  rw [cartan_row (numbering τ), ite_eq_right hne]

end GI.Equivalence.Ree
