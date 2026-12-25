module

public import GITheory.Auxiliary.Projection.Side

@[expose] public section

/-!
# Exact permutation labels for the two-correction problem

A solution is a permutation label, not a chosen correcting unit.
A simultaneous shift by two pure corrections leaves every solution
label unchanged, in both directions.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

namespace Side

variable (A : Side F G V) (B : Side F H V)

def solutions (x y : V) : Set (G × H) :=
  {t | ∃ (u : A.coeffˣ) (v : B.coeffˣ),
    push (push x (A.matrix (t.1,u))) (B.matrix (t.2,v)) = y}

theorem joint (hc : Cross (F := F) (V := V) A.coeff B.coeff)
    (hl : ∀ g, ∀ b ∈ B.coeff, (A.action g).val*b = b*(A.action g).val)
    (hr : ∀ h, ∀ a ∈ A.coeff, a*(B.action h).val = (B.action h).val*a)
    (ht : ∀ g h, (A.action g).val*(B.action h).val = (B.action h).val*(A.action g).val) :
    Cross A.operators B.operators := by
  have step (a : RowEnd F V) (h : ∀ b ∈ B.coeff, a*b = b*a)
      (e : ∀ l, a*(B.action l).val = (B.action l).val*a) :
      ∀ b ∈ B.operators, a*b = b*a := by
    rintro b (hb|⟨⟨g,u⟩,rfl⟩)
    · exact h _ hb
    · rw [B.eval,Units.val_mul,← mul_assoc,e,mul_assoc,h _ (extend_mem _),mul_assoc]
  rintro a (ha|⟨⟨g,u⟩,rfl⟩)
  · exact step _ (hc _ ha) (fun l => hr l _ ha)
  · intro b hb
    have he := step _ (hl g) (ht g) b hb
    have hf := step _ (hc _ (extend_mem u)) (fun l => hr l _ (extend_mem _)) b hb
    rw [A.eval,Units.val_mul,mul_assoc,hf,← mul_assoc,he,mul_assoc]

variable {A B} (h : Cross A.operators B.operators)

include h in
theorem shift_pair (g : G) (t : H) (a u : A.coeffˣ) (b v : B.coeffˣ) :
    push (push x (A.matrix (g,a))) (B.matrix (t,b)) = shift y (extend u) (extend v) ↔
    push (push x (A.matrix (g,a*u))) (B.matrix (t,b*v)) = y := by
  rw [shifted_iff (h _ (A.ext_mem u) _ (B.mat_mem (t,b)))]
  rw [← A.correction,← B.correction,← map_mul,← map_mul]
  simp only [Prod.mk_mul_mk, mul_one]

include h in
theorem shift_exact (u : A.coeffˣ) (v : B.coeffˣ) :
    A.solutions B x (shift y (extend u) (extend v)) = A.solutions B x y := by
  ext t
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨a*u,b*v,(shift_pair h _ _ _ _ _ _).mp e⟩
  · rintro ⟨a,b,e⟩
    exact ⟨a*u⁻¹,b*v⁻¹,(shift_pair h _ _ _ _ _ _).mpr (by simpa using e)⟩

def simultaneous (h : Cross A.operators B.operators) :
    A.Pair × B.Pair →* (RowEnd F V)ˣ where
  toFun t := A.matrix t.1 * B.matrix t.2
  map_one' := by simp
  map_mul' p q := by
    have he : B.matrix p.2 * A.matrix q.1 = A.matrix q.1 * B.matrix p.2 :=
      Units.ext (h.symm _ (B.mat_mem _) _ (A.mat_mem _))
    rw [Prod.fst_mul,Prod.snd_mul,map_mul,map_mul,mul_assoc,
      ← mul_assoc (A.matrix q.1),← he,mul_assoc (B.matrix p.2),← mul_assoc]

include h in
theorem ternary (x y : V) : TernaryClosed (A.solutions B x y) := by
  rintro ⟨g,i⟩ ⟨k,j⟩ ⟨l,m⟩ ⟨a,b,hab⟩ ⟨c,d,hcd⟩ ⟨e,f,hef⟩
  let p : A.Pair × B.Pair := ((g,a),(i,b))
  let q : A.Pair × B.Pair := ((k,c),(j,d))
  let r : A.Pair × B.Pair := ((l,e),(m,f))
  change push x (simultaneous h p) = y at hab
  change push x (simultaneous h q) = y at hcd
  change push x (simultaneous h r) = y at hef
  refine ⟨a*c⁻¹*e,b*d⁻¹*f,?_⟩
  change push x (simultaneous h (p*q⁻¹*r)) = y
  rw [map_mul,map_mul,map_inv,push_mul,push_mul,hab,← hcd,push_inv,hef,hcd]

end Side

end GI.Auxiliary.Projection
