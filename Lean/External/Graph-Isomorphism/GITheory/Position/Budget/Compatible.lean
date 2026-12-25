module

public import GIModel.Table
public import GITheory.Position.Batches.Coefficients

@[expose] public section

/-!
# Tables of transporter constraints up to row units

A lift is a linear isomorphism, written on the right. Products of lifts
may differ from the lift of the product by a unit at the target. Moving
units across a lift is the only covariance required. Both rules are
oriented, so they can be applied directly to the algebra at a target row.
-/

namespace GI.Position.BudgetTest

open Batches

variable {G I F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]

structure Transport (ρ : RightAction G I) (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  lift : G → (RowEnd F V)ˣ
  units : I → Subgroup (RowEnd F V)ˣ
  one : lift 1 = 1
  defect : ∀ g h j, ∃ a ∈ units j, lift g * lift h = lift (g*h) * a
  slide : ∀ i h a, a ∈ units i → ∃ b ∈ units (ρ.act i h), a * lift h = lift h * b

namespace Transport

variable {ρ : RightAction G I} (T : Transport ρ F V)

def fiber (i j : I) (g : G) (a : (RowEnd F V)ˣ) : Prop :=
  ρ.act i g = j ∧ ∃ b ∈ T.units j, a = T.lift g * b

variable {i j k : I} {g h : G} {a b : (RowEnd F V)ˣ}

theorem canon (i : I) (g : G) : T.fiber i (ρ.act i g) g (T.lift g) :=
  ⟨rfl,1,(T.units _).one_mem,(mul_one _).symm⟩

theorem mul (ha : T.fiber i j g a) (hb : T.fiber j k h b) :
    T.fiber i k (g*h) (a*b) := by
  obtain ⟨hi,c,hc,rfl⟩ := ha
  obtain ⟨hj,d,hd,rfl⟩ := hb
  obtain ⟨u,hu,he⟩ := T.slide j h c hc
  rw [hj] at hu
  obtain ⟨v,hv,hv'⟩ := T.defect g h k
  refine ⟨by rw [ρ.act_mul,hi,hj],v*(u*d),(T.units _).mul_mem hv ((T.units _).mul_mem hu hd),?_⟩
  rw [← mul_assoc, mul_assoc (T.lift g) c, he, ← mul_assoc, hv']
  simp only [mul_assoc]

theorem inv (ha : T.fiber i j g a) : T.fiber j i g⁻¹ a⁻¹ := by
  have hg := (ρ.act_eq_iff i j g).mp ha.1
  have h := T.mul ha (T.canon j g⁻¹)
  rw [hg,mul_inv_cancel] at h
  obtain ⟨c,hc,e⟩ := h.2
  rw [T.one,one_mul] at e
  refine ⟨hg,c⁻¹,(T.units _).inv_mem hc,?_⟩
  rw [← e,mul_inv_rev,mul_inv_cancel_left]

def cells (x y : V) : Table G I :=
  fun i j => {g | ∃ a, T.fiber i j g a ∧ a.val.unop x = y}

theorem compatible (x y : V) : Compatible ρ (T.cells x y) := by
  constructor
  · rintro i j g ⟨a,ha,_⟩
    exact ha.1
  · rintro i i' j j' g h k ⟨a,ha,ex⟩ ⟨b,hb,ey⟩ ⟨c,hc,ez⟩
    refine ⟨_,T.mul (T.mul ha (T.inv hb)) hc,?_⟩
    rw [Units.val_mul,Units.val_mul,row_mul,row_mul,ex,← ey,
      ← row_mul b.val,Units.mul_inv,row_one,ez,ey]

end Transport
end GI.Position.BudgetTest
