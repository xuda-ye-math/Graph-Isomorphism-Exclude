module

public import GITheory.Auxiliary.SingleExponential.Rectangle.Witness

@[expose] public section

/-!
# Signed motions with witnesses in the original systems

The chosen operators are available on the ordered modules. Their
ambient witnesses only certify the relation with the original
coefficient cosets. The signs act in the same way on either side.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Rectangle

open GI.FiniteAlgebra GI.Position GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Residue Module MulOpposite

section One

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]

structure SignedSide (E : Family F G (RowEnd F V)) where
  lift : ∀ g, Adjusted E g
  one : (lift 1).matrix = 1
  sign : ∀ g k, (lift (g*k)).matrix = (lift g).matrix*(lift k).matrix ∨
    (lift (g*k)).matrix = -((lift g).matrix*(lift k).matrix)

variable {E : Family F G (RowEnd F V)}

def Adjustment.signed [Finite (RowEnd F V)] [IsSimpleRing E.coeff] (a : Adjustment E)
    (z : Model.Signed a.action) : SignedSide E :=
  ⟨a.result z,a.result_one z,a.result_sign z⟩

theorem SignedSide.defect (s : SignedSide E) (g k : G) :
    ∃ c : Fˣ, ∀ x, push x (s.lift (g*k)).matrix =
      (c : F) • push (push x (s.lift g).matrix) (s.lift k).matrix := by
  rcases s.sign g k with e|e
  · exact ⟨1,fun x => by rw [e,Units.val_one,one_smul,push_mul]⟩
  exact ⟨-1,fun x => by
    rw [e,Units.val_neg,Units.val_one,neg_smul,one_smul,push,Units.val_neg,unop_neg,
      LinearMap.neg_apply]
    rfl⟩

end One

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]
    {P R : Family F G W} {V U L : Submodule F W} (h : Components.Fixed P R V U L)
    [Finite W]

structure Movement where
  a : SignedSide (first h)
  b : SignedSide (second h)

namespace Movement

variable {h} (s : Movement h)

def p (g : G) := Classical.choose (right_witness h _ (s.a.lift g).valid)
def r (g : G) := Classical.choose (left_witness h _ (s.b.lift g).valid)

theorem hp (g : G) : P.allows g (s.p g) :=
  (Classical.choose_spec (right_witness h _ (s.a.lift g).valid)).1

theorem hr (g : G) : R.allows g (s.r g) :=
  (Classical.choose_spec (left_witness h _ (s.b.lift g).valid)).1

theorem p_apply (g : G) (x : U) :
    (push x (s.a.lift g).matrix).val = x.val*(s.p g).val :=
  (Classical.choose_spec (right_witness h _ (s.a.lift g).valid)).2 x

theorem r_apply (g : G) (x : L) :
    (push x (s.b.lift g).matrix).val = ((s.r g)⁻¹).val*x.val :=
  (Classical.choose_spec (left_witness h _ (s.b.lift g).valid)).2 x

theorem p_defect (g k : G) :
    ∃ c : Fˣ, ∀ x ∈ U, x*(s.p (g*k)).val = (c : F) • (x*(s.p g).val*(s.p k).val) := by
  obtain ⟨c,hc⟩ := s.a.defect g k
  refine ⟨c,fun x hx => ?_⟩
  have eq := congrArg Subtype.val (hc ⟨x,hx⟩)
  rw [s.p_apply,Submodule.coe_smul_of_tower,s.p_apply,s.p_apply] at eq
  exact eq

theorem r_defect (g k : G) :
    ∃ c : Fˣ, ∀ x ∈ L, ((s.r (g*k))⁻¹).val*x =
      (c : F) • (((s.r k)⁻¹).val*(((s.r g)⁻¹).val*x)) := by
  obtain ⟨c,hc⟩ := s.b.defect g k
  refine ⟨c,fun x hx => ?_⟩
  have eq := congrArg Subtype.val (hc ⟨x,hx⟩)
  rw [s.r_apply,Submodule.coe_smul_of_tower,s.r_apply,s.r_apply] at eq
  exact eq

theorem p_central (g : G) (a : P.coeff) (x : W) (hx : x ∈ U) :
    x*a.val*(s.p g).val = x*(s.p g).val*a.val := by
  have e := (s.a.lift g).central (h.rightAct a) ⟨a,rfl⟩
  let y : U := ⟨x,hx⟩
  have eq := congrArg (fun z : RowEnd F U => (z.unop y).val) e.symm.eq
  change (push ((h.rightAct a).unop y) (s.a.lift g).matrix).val =
    ((h.rightAct a).unop (push y (s.a.lift g).matrix)).val at eq
  rw [s.p_apply,h.rightAct_apply,h.rightAct_apply,s.p_apply] at eq
  exact eq

theorem r_central (g : G) (b : R.coeff) (x : W) (hx : x ∈ L) :
    ((s.r g)⁻¹).val*(b.val*x) = b.val*(((s.r g)⁻¹).val*x) := by
  have e := (s.b.lift g).central (h.leftAct (op b)) ⟨op b,rfl⟩
  let y : L := ⟨x,hx⟩
  have eq := congrArg (fun z : RowEnd F L => (z.unop y).val) e.symm.eq
  change (push ((h.leftAct (op b)).unop y) (s.b.lift g).matrix).val =
    ((h.leftAct (op b)).unop (push y (s.b.lift g).matrix)).val at eq
  rw [s.r_apply,h.leftAct_apply,h.leftAct_apply,s.r_apply] at eq
  exact eq

end Movement

end GI.Auxiliary.SingleExponential.Rectangle
