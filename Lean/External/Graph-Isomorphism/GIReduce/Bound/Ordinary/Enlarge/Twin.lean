module

public import GIReduce.Bound.Ordinary.Enlarge.Silence
public import GIReduce.Bound.Ordinary.Diagonal.Simple

@[expose] public section

/-!
# A paired diagonal problem on the original point fibers

The two kernel groupings need not coincide. Both sides nevertheless
transport the original fibers by the same permutation of the top,
so the diagonal reduction uses the original row size bound.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A : x.Side)

theorem original_moves (g : A.Hull) (t : Fin n) :
    x.P.owner (A.point g t) = x.P.rows (A.read g) (x.P.owner t) := by
  obtain ⟨u,hu,he⟩ := A.E.P.replay g (A.E.P.owner t)
  have hv : x.P.points u.val t = A.point g t := he _ rfl
  have ht : x.P.top u.val = A.read g := hu
  rw [← hv,x.P.moves,ht]

theorem original_back (g : A.Hull) (t : Fin n) :
    x.P.owner ((A.point g)⁻¹ t) = (x.P.rows (A.read g))⁻¹ (x.P.owner t) := by
  have he := A.original_moves g⁻¹ t
  rwa [map_inv,map_inv,map_inv] at he

variable (B : x.Side)

def twin : Twin (A.Pairs B) Q k n where
  top := A.top B
  rows := RightAction.ofPerm x.P.rows
  side r := if r = 0 then RightAction.ofPerm (A.point.comp (A.left B))
    else RightAction.ofPerm (B.point.comp (A.right B))
  fiber i := {t | x.P.owner t = i}
  moves := by
    rintro r g _ t rfl
    split
    · exact A.original_back _ _
    change x.P.owner ((B.point (A.right B g))⁻¹ t) = (x.P.rows (A.top B g))⁻¹ (x.P.owner t)
    rw [A.common]
    exact B.original_back _ _

def diagonal : Paired d ((s+n)+(s+n)) s k n (A.Pairs B) Q where
  system := A.twin B
  cover := A.pairAction B
  faithful := A.pair_injective B
  generators := (A.pairNumbered B).gens
  generated := (A.pairNumbered B).generated
  numbered := x.numbered
  onto := A.onto_top B
  incidence i t := decide (x.P.owner t = i)
  incidence_eq _ _ := decide_eq_true_iff

theorem side_bounded (r : Fin 2) : GammaHat d ((A.twin B).side r).toPerm.range :=
  GammaHat.of_surjective _ (MonoidHom.rangeRestrict_surjective ((A.twin B).side r).toPerm)
    (A.pairNumbered B).classBound

theorem left_row (i : Fin k) (g : A.Pairs B) :
    g ∈ (A.twin B).sides.rowKernel (Twin.tag 0 i) ↔
      A.top B g = 1 ∧ A.silent i (A.left B g) := by
  constructor
  · intro h
    exact ⟨h.1,((A.twin B).side_row _ _ _ h.1).mp h⟩
  exact fun h => ((A.twin B).side_row _ _ _ h.1).mpr h.2

theorem right_row (i : Fin k) (g : A.Pairs B) :
    g ∈ (A.twin B).sides.rowKernel (Twin.tag 1 i) ↔
      A.top B g = 1 ∧ B.silent i (A.right B g) := by
  constructor
  · intro h
    exact ⟨h.1,((A.twin B).side_row _ _ _ h.1).mp h⟩
  exact fun h => ((A.twin B).side_row _ _ _ h.1).mpr h.2

theorem left_equal (i j : Fin k) (h : A.label i = A.label j) :
    (A.twin B).sides.rowKernel (Twin.tag 0 i) = (A.twin B).sides.rowKernel (Twin.tag 0 j) := by
  ext g
  rw [A.left_row,A.left_row]
  exact and_congr_right fun hg => A.silent_uniform _ _ h _ hg

theorem right_equal (i j : Fin k) (h : B.label i = B.label j) :
    (A.twin B).sides.rowKernel (Twin.tag 1 i) = (A.twin B).sides.rowKernel (Twin.tag 1 j) := by
  ext g
  rw [A.right_row,A.right_row]
  exact and_congr_right fun hg => B.silent_uniform _ _ h _ ((A.common B g).symm.trans hg)

end GI.Faithful.Linked.Presented.Side
