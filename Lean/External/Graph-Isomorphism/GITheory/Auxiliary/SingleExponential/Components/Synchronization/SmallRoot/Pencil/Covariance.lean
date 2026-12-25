module

public import GITheory.Auxiliary.SingleExponential.Operators.Orientation

@[expose] public section

/-!
# Covariance of a projected comparison

The only generators needed to transport an omitted space are the
left multipliers and the omitted label actions. A change of coordinates
can be semilinear on the field, since scalar multiplication already
belongs to the left multipliers.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Common Module MulOpposite


variable {K G C V : Type} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V] {B : Coefficients K G C} {P : Anchor B V}

theorem test_moved (Q : Question P) (x y : V) (g : G) (s : Cˣ) :
    Q.test x y g s ↔ Q.test (P.move g s x) y 1 1 := by
  have e : Q.test x (P.move g s x) g s := Q.retain rfl
  constructor
  · intro h
    simpa only [inv_mul_cancel, Coefficients.inverse, Coefficients.product,
      map_inv] using Q.times (Q.inverse e) h
  intro h
  simpa only [mul_one, Coefficients.product, map_one] using Q.times e h

structure Preserves (Q : Question P) (f : V → V) (a : C → C) : Prop where
  same : ∀ {x y}, Q.test x y 1 1 → Q.test (f x) (f y) 1 1
  kernel : ∀ {x b}, b ∈ Q.D x → a b ∈ Q.D (f x)

structure Intertwines (P : Anchor B V) (f : V →+ V) (a : C → C) : Prop where
  left : ∀ x b, f (P.left x b) = P.left (f x) (a b)
  right : ∀ x b, f (P.right x b) = P.right (f x) (a b)

namespace Intertwines

variable {f : V →+ V} {a : C → C} (h : Intertwines P f a)
include h

theorem precise : Preserves P.exactTest f a where
  same {x y} e := by
    change P.move 1 1 x = y at e
    change P.move 1 1 (f x) = f y
    rw [P.move_one] at e ⊢
    rw [e]
  kernel {x b} e := by
    change P.right x b = P.left x b at e
    change P.right (f x) (a b) = P.left (f x) (a b)
    rw [← h.right, ← h.left,e]

theorem flip : Intertwines P.flip f (fun b => op (a b.unop)) where
  left x b := h.right x b.unop
  right x b := h.left x b.unop

variable {L : Subgroup G}
    (move : ∀ g : L, ∃ t : L, ∀ x, f (P.ρ.act g x) = P.ρ.act t (f x))
    (d : L ≤ B.σ.ker)

include move

theorem space_mem {x y : V} (hx : x ∈ space (P.omitted d) y) :
    f x ∈ space (P.omitted d) (f y) := by
  obtain ⟨u,hu,rfl⟩ := mem.mp hx
  refine Algebra.adjoin_induction (p := fun b _ => ∀ y, f (b.unop y) ∈
    space (P.omitted d) (f y)) ?_ ?_ ?_ ?_ hu y
  · rintro _ (⟨b,rfl⟩ | ⟨g,rfl⟩) v
    · exact mem.mpr ⟨_,P.pre_mem d (op (a b.unop)),(h.left v b.unop).symm⟩
    obtain ⟨t,e⟩ := move g
    exact mem.mpr ⟨_,P.rows_mem d t,(e v).symm⟩
  · intro r v
    refine mem.mpr ⟨_, P.pre_mem d (op (a (algebraMap K C r))), ?_⟩
    refine (h.left v (algebraMap K C r)).symm.trans ?_
    apply congrArg f
    change (P.pre (algebraMap K Cᵐᵒᵖ r)).unop v = _
    rw [P.pre.commutes]
  · intro b c _ _ hb hc v
    change f (b.unop v + c.unop v) ∈ _
    rw [map_add]
    exact Submodule.add_mem _ (hb v) (hc v)
  intro b c _ _ hb hc v
  rw [row_mul]
  exact space_le (hb v) (hc _)

variable [L.Normal] [Finite C]

theorem first : Preserves (P.first d) f a where
  same {x y} e := by
    change space (P.omitted d) (P.byRight 1 1 x) = space (P.omitted d) y at e
    change space (P.omitted d) (P.byRight 1 1 (f x)) = space (P.omitted d) (f y)
    rw [P.byRight_one] at e ⊢
    exact le_antisymm
      (space_le (h.space_mem move d (e.le (gen _ _))))
      (space_le (h.space_mem move d (e.ge (gen _ _))))
  kernel {x b} e := by
    apply ((P.probe d).mem_algebra _).mpr
    rw [← h.right]
    exact h.space_mem move d (((P.probe d).mem_algebra _).mp e)

theorem second : Preserves (P.second d) f a := by
  let _ : Finite Cᵐᵒᵖ := Finite.of_injective unop unop_injective
  have t := h.flip.first move d
  refine ⟨?_, fun {x b} e => t.kernel (x := x) (b := op b) e⟩
  intro x y e
  change (P.flip.first d).test x y 1 (turn (1 : Cˣ)⁻¹) at e
  change (P.flip.first d).test (f x) (f y) 1 (turn (1 : Cˣ)⁻¹)
  rw [inv_one,show turn (1 : Cˣ) = 1 from rfl] at e ⊢
  exact t.same e

theorem projected (rev : Bool) : Preserves (P.projected d rev) f a := by
  cases rev
  · exact h.first move d
  · exact h.second move d

end Intertwines

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
