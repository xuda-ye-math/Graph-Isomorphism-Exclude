module

public import GITheory.Auxiliary.SingleExponential.Operators.Squeeze
public import GITheory.Auxiliary.SingleExponential.Pair

@[expose] public section

/-!
# Label sets of the comparison tests

A target test uses only one source stabilizer and one transfer.
Coset tails can be moved into the target even when they move the
base field. Labels in an omitted subgroup are free source moves.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection GI.Auxiliary.Common

namespace Question

variable {P} (Q : Question P) {x y z : V} {g h : G}

def solutions (x y : V) : Set G := {g | ∃ s, Q.test x y g s}

theorem compose (u : g ∈ Q.solutions x y) (v : h ∈ Q.solutions y z) :
    g*h ∈ Q.solutions x z := by
  obtain ⟨s,hs⟩ := u
  obtain ⟨t,ht⟩ := v
  exact ⟨_,Q.times hs ht⟩

theorem inv (h : g ∈ Q.solutions x y) : g⁻¹ ∈ Q.solutions y x := by
  obtain ⟨s,hs⟩ := h
  exact ⟨_,Q.inverse hs⟩

theorem ternary (x y : V) : TernaryClosed (Q.solutions x y) :=
  fun _ _ _ a b c => Q.compose (Q.compose a (Q.inv b)) c

def stabilizer (x : V) : Subgroup G where
  carrier := Q.solutions x x
  one_mem' := ⟨1,Q.one x⟩
  mul_mem' := Q.compose
  inv_mem' := Q.inv

theorem necessary (x y : V) : P.exactTest.solutions x y ⊆ Q.solutions x y := by
  rintro g ⟨s,hs⟩
  exact ⟨s,Q.retain hs⟩

theorem full_iff (x y : V) (l : List G) (top : listGroup l = ⊤) :
    Q.solutions x y = Set.univ ↔
      1 ∈ Q.solutions x y ∧ ∀ g ∈ l, g ∈ Q.solutions x x := by
  constructor
  · intro e
    have all (g : G) : g ∈ Q.solutions x y := e.symm ▸ Set.mem_univ g
    exact ⟨all 1,fun g _ => by simpa using Q.compose (all g) (Q.inv (all 1))⟩
  rintro ⟨hone,hg⟩
  have le : listGroup l ≤ Q.stabilizer x := (Subgroup.closure_le _).mpr fun g => hg g
  rw [top] at le
  refine Set.eq_univ_of_forall fun g => ?_
  have h : g ∈ Q.solutions x x := le (Subgroup.mem_top g)
  simpa using Q.compose h hone

theorem source (e : Q.solutions x y = Set.univ) (g : G) : g ∈ Q.solutions x x := by
  have all (h : G) : h ∈ Q.solutions x y := e.symm ▸ Set.mem_univ h
  simpa using Q.compose (all g) (Q.inv (all 1))

theorem unrestricted (e : Q.solutions x y = Set.univ) (full : Q.D x = ⊤) : Q.Free x :=
  Q.free (Q.source e) full

theorem tail (x y : V) (g r : G) (s : Cˣ) :
    Q.test x y (g*r) s ↔ Q.test x (P.ρ.act r⁻¹ y) g s := by
  have m (u : G) (v : V) : Q.test v (P.ρ.act u v) u 1 :=
    Q.retain (by rw [Anchor.move,inv_one,Units.val_one,P.right_one,P.left_one])
  constructor
  · intro h
    simpa only [mul_inv_cancel_right,Coefficients.product,map_one,mul_one] using
      Q.times h (m r⁻¹ y)
  intro h
  simpa only [Semi.reverse,Coefficients.product,map_one,mul_one] using
    Q.times h (m r (P.ρ.act r⁻¹ y))

theorem drop (a : G) (ha : a ∈ Q.solutions x x) :
    a*g ∈ Q.solutions x y ↔ g ∈ Q.solutions x y :=
  ⟨fun h => by simpa using Q.compose (Q.inv ha) h,Q.compose ha⟩

theorem reverse_iff [Finite C] (T : Question P.flip) (x y : V) :
    T.reverse.solutions x y = T.solutions x y := by
  ext g
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨_,hs⟩
  rintro ⟨t,ht⟩
  exact ⟨(back t)⁻¹,by change T.test _ _ _ (turn _); rwa [inv_inv,turn_back]⟩

end Question

namespace Anchor

theorem dropped [Finite C] {H : Subgroup G} [H.Normal] (h : H ≤ B.σ.ker) (x : V) (a : H) : a.val ∈ (P.first h).solutions x x := by
  refine ⟨1,?_⟩
  change space (P.omitted h) (P.byRight a 1 x) = space (P.omitted h) x
  rw [byRight,Units.val_one,P.right_one]
  exact le_antisymm (space_le (mem.mpr ⟨_,P.rows_mem h a,rfl⟩))
    (space_le (mem.mpr ⟨_,P.rows_mem h a⁻¹,P.ρ.cancel a x⟩))

theorem fixed_exact {x : V} (all : ∀ g, P.ρ.act g x = x) (g : G) :
    g ∈ P.exactTest.solutions x x :=
  ⟨1,by change P.move g 1 x = x; rw [move,inv_one,Units.val_one,right_one,left_one,all]⟩

theorem exact_free {x y : V} (r : P.exactTest.Free x)
    (t : 1 ∈ P.exactTest.solutions x y) : y = x ∧ ∀ g s, P.move g s x = y := by
  obtain ⟨s,hs⟩ := t
  have eq := (show P.move 1 s x = y from hs).symm.trans (r 1 s)
  exact ⟨eq,eq.symm ▸ r⟩

end Anchor
end GI.Auxiliary.SingleExponential.Operators
