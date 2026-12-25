module

public import GITheory.Auxiliary.SingleExponential.Components.Labels
public import GITheory.Auxiliary.SingleExponential.Components.Fixed

@[expose] public section

/-!
# Rectangles inside a charged submodule

The two idempotents give commuting projections even when the two
coefficient algebras do not commute. A moving lift identifies the
resulting pieces, and a stabilizer lift also preserves the two larger
one-sided ideals.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]

variable (P R : Family F G W) (V : Submodule F W)

def columns (e : P.Center) : Submodule F W where
  carrier := {x | x * e.val.val = x}
  zero_mem' := zero_mul _
  add_mem' {x y} hx hy := (add_mul x y _).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' c x hx := (smul_mul_assoc c x _).trans (congrArg (c • ·) hx)

def rows (f : R.Center) : Submodule F W where
  carrier := {x | f.val.val * x = x}
  zero_mem' := mul_zero _
  add_mem' {x y} hx hy := (mul_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' c x hx := (mul_smul_comm c _ x).trans (congrArg (c • ·) hx)

def piece (z : Address P R) := V ⊓ (columns P z.2 ⊓ rows R z.1)

theorem cut_eq {z : Address P R} {x : W} (hx : x ∈ piece P R V z) :
    cut P R z x = x :=
  (congrArg (· * z.2.val.val) hx.2.2).trans hx.2.1

theorem right_ideal {e : P.Center} {x : W} (hx : x ∈ columns P e) {a : W}
    (ha : e.val.val * a = a * e.val.val) : x * a ∈ columns P e := by
  change x * e.val.val = x at hx
  change x * a * e.val.val = x * a
  rw [mul_assoc,← ha,← mul_assoc,hx]

theorem left_ideal {f : R.Center} {x : W} (hx : x ∈ rows R f) {b : W}
    (hb : f.val.val * b = b * f.val.val) : b * x ∈ rows R f := by
  change f.val.val * x = x at hx
  change f.val.val * (b * x) = b * x
  rw [← mul_assoc,hb,mul_assoc,hx]

theorem right_stable (e : P.Center) (x : W) (hx : x ∈ columns P e)
    (a : W) (ha : a ∈ P.coeff) : x * a ∈ columns P e :=
  right_ideal P hx (congrArg Subtype.val (e.property.2.1 ⟨a,ha⟩))

theorem left_stable (f : R.Center) (x : W) (hx : x ∈ rows R f)
    (b : W) (hb : b ∈ R.coeff) : b * x ∈ rows R f :=
  left_ideal R hx (congrArg Subtype.val (f.property.2.1 ⟨b,hb⟩))

namespace Invariant

variable {P R V} (h : Invariant P R V)
include h

theorem cut_mem (z : Address P R) {x : W} (hx : x ∈ V) : cut P R z x ∈ piece P R V z := by
  refine ⟨h.right _ (h.left x hx _ z.1.val.property) _ z.2.val.property,?_,?_⟩
  · change _ * z.2.val.val = _
    rw [cut,mul_assoc _ z.2.val.val,show z.2.val.val * z.2.val.val = z.2.val.val from
      congrArg Subtype.val z.2.property.1.eq]
  · change z.1.val.val * _ = _
    rw [cut,← mul_assoc,← mul_assoc,show z.1.val.val * z.1.val.val = z.1.val.val from
      congrArg Subtype.val z.1.property.1.eq]

theorem right_piece (z : Address P R) (x : W) (hx : x ∈ piece P R V z)
    (a : W) (ha : a ∈ P.coeff) : x*a ∈ piece P R V z := by
  refine ⟨h.right _ hx.1 _ ha,right_stable P _ _ hx.2.1 _ ha,?_⟩
  exact (mul_assoc z.1.val.val x a).symm.trans (congrArg (· * a) hx.2.2)

theorem left_piece (z : Address P R) (x : W) (hx : x ∈ piece P R V z)
    (b : W) (hb : b ∈ R.coeff) : b*x ∈ piece P R V z := by
  refine ⟨h.left _ hx.1 _ hb,?_,left_stable R _ _ hx.2.2 _ hb⟩
  exact (mul_assoc b x z.2.val.val).trans (congrArg (b * ·) hx.2.1)

variable [Finite W]

theorem carry {z : Address P R} {x : W} (hx : x ∈ piece P R V z)
    {g : G} {p r : Wˣ} (hp : P.allows g p) (hr : R.allows g r) :
    (r⁻¹).val*x*p.val ∈ piece P R V ((motion P R).act z g) := by
  have t : Pass P R x ((r⁻¹).val*x*p.val) g p r :=
    ⟨hp,hr,(Pass.eq_iff _ _).mpr rfl⟩
  have eq := (Pass.eq_iff _ _).mp (cut_pass t z).eq
  rw [cut_eq P R V hx] at eq
  exact eq.symm ▸ h.cut_mem _ (h.move _ _ _ hp hr _ hx.1)

theorem transfer {z w : Address P R} {g : G} (hg : (motion P R).act z g = w)
    {p r : Wˣ} (hp : P.allows g p) (hr : R.allows g r) {x : W} (hx : x ∈ piece P R V z) :
    (r⁻¹).val*x*p.val ∈ piece P R V w :=
  hg ▸ h.carry hx hp hr

theorem fixed (z : Address P R) (K : Subgroup G) (hk : K ≤ (motion P R).stabilizer z) :
    Fixed (P.reindex K.subtype) (R.reindex K.subtype) (piece P R V z)
      (columns P z.2) (rows R z.1) := by
  refine ⟨⟨h.right_piece z,h.left_piece z,?_⟩,inf_le_right.trans inf_le_left,
    inf_le_right.trans inf_le_right,right_stable P _,left_stable R _,?_,?_,?_,?_⟩
  · intro g p r hp hr x hx
    exact h.transfer (g := g.val) (hk g.property) hp hr hx
  · intro g p hp x hx
    have he : P.labels.act z.2 g.val = z.2 := congrArg Prod.snd (hk g.property)
    exact right_ideal P hx ((P.fixed_iff (g := g.val) hp _).mp he)
  · intro g r hr x hx
    have he : R.labels.act z.1 g.val = z.1 := congrArg Prod.fst (hk g.property)
    exact left_ideal R hx ((R.fixed_iff (g := g.val) hr _).mp he)
  · intro x hx b
    exact (mul_assoc b x z.2.val.val).trans (congrArg (b * ·) hx)
  · intro x hx a
    exact (mul_assoc z.1.val.val x a).symm.trans (congrArg (· * a) hx)

end Invariant
end GI.Auxiliary.SingleExponential.Components
