module

public import GIE.WL.Compare
public import GIE.Selection.Class

@[expose] public section

/-! # Least qualifying class on the actual induced subgraph -/

noncomputable section
namespace GIE.WL

open GI GIE.Pieces GIE.Boundary GIE.Closure
open GIE.Selection (bare W localColor)
open scoped Classical

variable {n t k : ℕ} {A : Piece n}

theorem paired_domain (A : Piece n) (t : ℕ) (S : Subtype A.interior → Prop) :
    paired (W A) (localColor A) t S = paired (W A) (pair (W A)) t S := by
  have col (x y z w : Subtype A.interior) :
      localColor A x y = localColor A z w ↔ pair (W A) x y = pair (W A) z w := by
    rw [Selection.localColor,Selection.localColor,Selection.χ,Selection.χ,
      Codec.nat.injective.eq_iff,pair_equal]
  have s : start (fun v => localColor A v v) S = start (fun v => pair (W A) v v) S := by
    funext x y
    simp only [start,col]
  have e : step (tag (W A) (localColor A)) t = step (tag (W A) (pair (W A))) t := by
    unfold step refine balanced
    simp only [tag,Prod.mk.injEq,col]
  unfold paired cl final
  rw [e,s]

variable {V : Type} [Fintype V]

/-- A condition on a graph alone. The embedding may use vertices
outside the diagonal class, and the empty embedding is legal. -/
def qualifies (F : SimpleGraph V) (t k : ℕ) (x : V) : Prop :=
  ∃ r ≤ k, ∃ u : Fin r ↪ V,
    ∀ y, pair F y y = pair F x x →
      paired F (pair F) t (fun z => z ∈ Set.range u) y

def leastClass (F : SimpleGraph V) (t k : ℕ) (x : V) : Prop :=
  qualifies F t k x ∧ ∀ y, qualifies F t k y → pair F x x ≤ pair F y y

theorem test (x : Subtype A.interior) :
    Selection.admits A t k x ↔ qualifies (W A) t k x := by
  simp only [Selection.admits,x.property,true_and,qualifies,Selection.dial,
    Triples.dial,pair_equal,paired_domain]

theorem chosen (x : Subtype A.interior) :
    Selection.chosen A t k x ↔ leastClass (W A) t k x := by
  unfold Selection.chosen leastClass
  rw [Selection.good_iff,test]
  apply and_congr_right
  intro _
  constructor
  · intro h y e
    apply not_lt.mp
    exact fun l => ((pair_order A y y x x).mpr l).not_ge
      (h y (Selection.good_iff.mpr ((test y).mpr e)))
  · intro h y e
    let z : Subtype A.interior := ⟨y,e.1⟩
    exact not_lt.mp fun l => ((pair_order A z z x x).mp l).not_ge
      (h z ((test z).mp (Selection.good_iff.mp e)))

end GIE.WL
