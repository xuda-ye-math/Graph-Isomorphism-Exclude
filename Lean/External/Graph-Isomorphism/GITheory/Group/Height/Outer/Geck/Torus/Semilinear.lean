module

public import GITheory.Group.Height.Outer.Geck.Torus.Basic
public import GITheory.Group.Height.Outer.PSL2.Field

@[expose] public section

/-!
# Semilinear action on one root group

An automorphism preserving a root group and the torus induces an
additive bijection on the coefficient field. Every nonzero square
is a torus multiplier, so the normalized bijection is multiplicative
on squares. Differences of squares give multiplicativity everywhere.
-/

noncomputable section

namespace GI.Geck.Bruhat.RootWeights

variable {G I : Type*} [Group G] {H : Subgroup G} {X : I → Subgroup G}
    {F : I → Type*} [∀ i, Field (F i)] (w : RootWeights H X F)

/-- A semilinear formula for the action of a group automorphism on one root. -/
structure Action (i : I) (a : MulAut G) where
  field : RingAut (F i)
  coeff : F i
  ne : coeff ≠ 0
  apply : ∀ u, a (w.x i u) = w.x i (field u * coeff)

namespace Action

variable {w : RootWeights H X F} {i : I} {a b : MulAut G}

def mul (r : w.Action i a) (s : w.Action i b) : w.Action i (a*b) where
  field := r.field * s.field
  coeff := r.field s.coeff * r.coeff
  ne := mul_ne_zero ((map_ne_zero r.field).mpr s.ne) r.ne
  apply u := by
    rw [MulAut.mul_apply,s.apply,r.apply,map_mul,RingAut.mul_apply,mul_assoc]

theorem field_unique (r s : w.Action i a) : r.field = s.field := by
  have he (u) := w.inj i ((r.apply u).symm.trans (s.apply u))
  have hc : r.coeff = s.coeff := by simpa using he 1
  ext u
  exact mul_right_cancel₀ s.ne (by rw [← hc,he,hc])

end Action

variable (i : I) (a : MulAut G) (hx : (X i).map a.toMonoidHom = X i)

include hx in
theorem on_root (u : F i) : ∃ v, a (w.x i u) = w.x i v := by
  have hm : a (w.x i u) ∈ X i := hx.le (Subgroup.mem_map_of_mem a.toMonoidHom (w.x_mem i u))
  obtain ⟨v,hv⟩ := (w.mem i _).mp hm
  exact ⟨v,hv.symm⟩

variable [Finite (F i)]

def parameter : F i ≃+ F i :=
  let f (u : F i) := (w.on_root i a hx u).choose
  have he (u) : a (w.x i u) = w.x i (f u) := (w.on_root i a hx u).choose_spec
  have hi : Function.Injective f := fun u v h =>
    w.inj i (a.injective ((he u).trans ((congrArg (w.x i) h).trans (he v).symm)))
  { toEquiv := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
    map_add' := by
      intro u v
      apply w.inj i
      change w.x i (f (u+v)) = w.x i (f u + f v)
      rw [← he,w.add,map_mul,he,he,w.add] }

private theorem parameter_apply (u : F i) :
    a (w.x i u) = w.x i (w.parameter i a hx u) :=
  (w.on_root i a hx u).choose_spec

variable (ht : H.map a.toMonoidHom = H) (hs : w.Squares)

include ht hs in
private theorem square_product (u v : F i) :
    w.parameter i a hx (u^2*v) * w.parameter i a hx 1 =
      w.parameter i a hx (u^2) * w.parameter i a hx v := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨h,hh⟩ := hs i (Units.mk0 u hu)
  let k : H := ⟨a h.val,ht.le (Subgroup.mem_map_of_mem a.toMonoidHom h.property)⟩
  have hm (z : F i) : w.parameter i a hx (u^2*z) =
      (w.χ i k).val * w.parameter i a hx z := by
    apply w.inj i
    have he := congrArg a (w.scale i h z)
    rw [map_mul,map_mul,map_inv,hh,Units.val_pow_eq_pow_val,w.parameter_apply i a hx,
      w.parameter_apply i a hx] at he
    exact he.symm.trans (w.scale i k _)
  have h1 := hm 1
  rw [mul_one] at h1
  rw [hm,h1]
  ring

include ht hs in
private theorem product (u v : F i) :
    w.parameter i a hx (u*v) * w.parameter i a hx 1 =
      w.parameter i a hx u * w.parameter i a hx v := by
  obtain ⟨z,t,rfl⟩ := LinearRoot.diff_sq u
  rw [sub_mul,map_sub,map_sub,sub_mul,sub_mul,w.square_product i a hx ht hs,
    w.square_product i a hx ht hs]

def action (ht : H.map a.toMonoidHom = H) (hs : w.Squares) : w.Action i a :=
  let r := w.parameter i a hx
  have hn : r 1 ≠ 0 := fun h => one_ne_zero (r.injective (h.trans (map_zero r).symm))
  let f (u) := r u / r 1
  have hi : Function.Injective f := fun _ _ he => r.injective ((div_left_inj₀ hn).mp he)
  { field :=
      { toEquiv := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
        map_add' := by
          intro u v
          change r (u+v) / r 1 = r u / r 1 + r v / r 1
          rw [map_add,add_div]
        map_mul' := by
          intro u v
          change r (u*v) / r 1 = r u / r 1 * (r v / r 1)
          field_simp
          exact w.product i a hx ht hs u v }
    coeff := r 1
    ne := hn
    apply := by
      intro u
      change a (w.x i u) = w.x i (r u / r 1 * r 1)
      rw [div_mul_cancel₀ _ hn]
      exact w.parameter_apply i a hx u }

end GI.Geck.Bruhat.RootWeights

end
