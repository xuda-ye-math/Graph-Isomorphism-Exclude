module

public import GIReduce.Bound.LogSquared.Listed.Positions

@[expose] public section

/-!
# Starting the return at a full denominator

Keep the actual terminal alternative of the plan. If the whole
cover was reached we need only the diagonal test on the positions.
Otherwise the solver gets the very section found during ascent.
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra.Transport
variable {d cap : ℕ} (t : TopQuestion d) (K : Cyclic.Block)


variable (B : Slice t.J) (h : B.group = ⊤)

include h in
theorem full_iff (x y : t.Source) :
    t.quotient B x = t.quotient B y ↔ top t x = top t y := by
  constructor
  · exact fun he => congrArg (Wreath.projection B.cover.denote (Fin t.q)) he
  intro he
  have hc : Nat.card B.cover.denote = 1 := by
    change Nat.card (t.J.cover.group ⧸ B.group) = 1
    rw [← Subgroup.index_eq_card,h,Subgroup.index_top]
  exact Wreath.ext (funext fun _ => (Nat.card_eq_one_iff_unique.mp hc).1.allEq _ _) he

theorem fits : (test t).n ≤ d^2 := by
  rw [sq]
  exact Nat.mul_le_mul t.short t.short

def beginAt (h : B.group = ⊤) : t.AtSlice B :=
  let r := K.solve d (test t) (fits t) (Filter.small _ _ _)
  ⟨⟨Filter.restore (free t) (positions t) Window.diagonal (both t) (injective t) r,1⟩,by
    intro z
    rw [Filter.correct _ _ _ _ _ (K.valid _ _ _ _),free_iff,agrees,full_iff t B h,and_assoc]⟩

theorem begin_short {a} (ha : (beginAt t K B h).data.answer = some a) :
    a.generators.length ≤ t.measure^108 := by
  refine (Filter.length _ _ _ _ (injective t) ha).trans ?_
  exact (Nat.pow_le_pow_left (by omega : t.points + t.points ≤ 4*t.points) 2).trans t.step_cap

inductive EndAt (cap : ℕ) (B : Slice t.J) where
  | full (h : B.group = ⊤)
  | large (u : B.Found (.full t.J)) (h : cap < B.width u.upper)

def endpoint : {B : Slice t.J} → (P : Plan cap B) → EndAt t cap P.last
  | _, .done _ h => .full h
  | _, .stop _ u h => .large u h
  | _, .step _ _ _ P => endpoint P

end GI.LogSquared.Listed
