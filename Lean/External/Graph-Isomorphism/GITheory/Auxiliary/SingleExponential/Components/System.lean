module

public import GITheory.Auxiliary.Residue.Products
public import GITheory.Auxiliary.Radical.Normalize
public import GITheory.Group.Cover

@[expose] public section

/-!
# Two normalizing families over a common permutation label

Both lifts multiply in word order. The left matrix is the inverse of
the original reversed lift. Arbitrary corrections can therefore be
carried through a product or an inverse without choosing new sections.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Family

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    (P : Family F G W)

def lifts : Subgroup (G × Wˣ) where
  carrier := {t | P.allows t.1 t.2}
  one_mem' := P.identity
  mul_mem' := P.times
  inv_mem' := P.inverse

theorem projects : Function.Surjective (fun t : P.lifts => t.val.1) :=
  fun g => ⟨⟨(g,P.lift g),P.base g⟩,rfl⟩

theorem kernel (p : Wˣ) : (1,p) ∈ P.lifts ↔ p.val ∈ P.coeff := P.one_iff p

end GI.Auxiliary.Residue.Family

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]

structure Pass (P R : Family F G W) (x y : W) (g : G) (p r : Wˣ) : Prop where
  right : P.allows g p
  left : R.allows g r
  eq : x * p.val = r.val * y

def solutions (P R : Family F G W) (x y : W) : Set G :=
  {g | ∃ p r, Pass P R x y g p r}

def onRight (P R : Family F G W) (x y : W) (g : G) (p : Wˣ) : Prop :=
  ∃ r, Pass P R x y g p r

def onLeft (P R : Family F G W) (x y : W) (g : G) (r : Wˣ) : Prop :=
  ∃ p, Pass P R x y g p r

namespace Pass

variable {P R : Family F G W} {x y z : W} {g h : G} {p r q t : Wˣ}

theorem mul (a : Pass P R x y g p r) (b : Pass P R y z h q t) :
    Pass P R x z (g*h) (p*q) (r*t) := by
  refine ⟨P.times a.right b.right,R.times a.left b.left,?_⟩
  rw [Units.val_mul,Units.val_mul,← mul_assoc,a.eq,mul_assoc,b.eq,mul_assoc]

theorem eq_iff (p r : Wˣ) :
    x * p.val = r.val * y ↔ (r⁻¹).val * x * p.val = y := by
  constructor
  · intro h
    rw [mul_assoc,h,Units.inv_mul_cancel_left]
  · rintro rfl
    rw [mul_assoc,Units.mul_inv_cancel_left]

variable [Finite W]

theorem one (P R : Family F G W) (x : W) : Pass P R x x 1 1 1 :=
  ⟨P.identity,R.identity,by simp⟩

theorem inv (a : Pass P R x y g p r) : Pass P R y x g⁻¹ p⁻¹ r⁻¹ := by
  refine ⟨P.inverse a.right,R.inverse a.left,?_⟩
  rw [← (eq_iff _ _).mp a.eq,mul_assoc,Units.mul_inv,mul_one]

end Pass

variable {P R : Family F G W} {x y z : W} {g h : G}

theorem compose (a : g ∈ solutions P R x y) (b : h ∈ solutions P R y z) :
    g*h ∈ solutions P R x z := by
  obtain ⟨p,r,hp⟩ := a
  obtain ⟨q,t,hq⟩ := b
  exact ⟨_,_,hp.mul hq⟩

variable [Finite W]

theorem reverse (a : g ∈ solutions P R x y) : g⁻¹ ∈ solutions P R y x := by
  obtain ⟨p,r,hp⟩ := a
  exact ⟨_,_,hp.inv⟩

theorem ternary (P R : Family F G W) (x y : W) : TernaryClosed (solutions P R x y) :=
  fun _ _ _ a b c => compose (compose a (reverse b)) c

def stabilizer (P R : Family F G W) (x : W) : Subgroup G where
  carrier := solutions P R x x
  one_mem' := ⟨_,_,Pass.one P R x⟩
  mul_mem' := compose
  inv_mem' := reverse

theorem full_iff (P R : Family F G W) (x y : W) (l : List G) (hl : listGroup l = ⊤) :
    solutions P R x y = Set.univ ↔
      1 ∈ solutions P R x y ∧ ∀ g ∈ l, g ∈ solutions P R x x := by
  constructor
  · intro hh
    have all (g : G) : g ∈ solutions P R x y := hh.symm ▸ Set.mem_univ _
    exact ⟨all 1,fun g _ => by simpa using compose (all g) (reverse (all 1))⟩
  · rintro ⟨e,f⟩
    have h : listGroup l ≤ stabilizer P R x := (Subgroup.closure_le _).mpr fun g => f g
    rw [hl] at h
    refine Set.eq_univ_of_forall fun g => ?_
    have hg : g ∈ solutions P R x x := h (Subgroup.mem_top g)
    simpa using compose hg e

/-- Pull back a target through actual permitted lifts of the final movement. -/
theorem tail_iff {p r : Wˣ} (hp : P.allows h p) (hr : R.allows h r) :
    g*h ∈ solutions P R x y ↔ g ∈ solutions P R x (r.val*y*(p⁻¹).val) := by
  have tail : h ∈ solutions P R (r.val*y*(p⁻¹).val) y :=
    ⟨p,r,hp,hr,by rw [mul_assoc,Units.inv_mul,mul_one]⟩
  exact ⟨fun e => by simpa using compose e (reverse tail),fun e => compose e tail⟩

omit [Finite W] in
theorem reindex_iff (P R : Family F G W) (x y : W) {H : Type*} [Group H]
    (f : H →* G) (k : H) :
    k ∈ solutions (P.reindex f) (R.reindex f) x y ↔ f k ∈ solutions P R x y := by
  constructor <;> rintro ⟨p,r,h⟩ <;> exact ⟨p,r,h.right,h.left,h.eq⟩

theorem translated (P R : Family F G W) (x y : W) (K : Subgroup G) (z : G) :
    solutions (P.reindex K.subtype) (R.reindex K.subtype) x
      ((R.lift z).val*y*((P.lift z)⁻¹).val) =
      {k : K | k.val*z ∈ solutions P R x y} := by
  ext k
  change _ ↔ k.val*z ∈ solutions P R x y
  rw [tail_iff (P.base z) (R.base z),reindex_iff]
  rfl

end GI.Auxiliary.SingleExponential.Components
