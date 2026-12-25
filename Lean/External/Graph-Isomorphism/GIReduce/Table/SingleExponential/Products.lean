module

public import GIReduce.Table.SingleExponential.Pivots
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Represented
public import GIReduce.Vector.Affine.Principal.Adjoin
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.LiftSpan

@[expose] public section

/-!
# Testing the products of projective generators

The lifted matrices need only represent the generators up to a
nonzero scalar in the extension field. Every product represents the
reversed word, and every element is such a word since the group is
finite. Bilinearity then permits the prime-field algebra basis in place
of all words. First-pivot elimination yields identical output lists.
-/

namespace GI.FiniteAlgebra.Partial

open Module GI.Vector.Coordinates.ChiefSection

variable {F A : Type} [Field F] [Ring A] [Algebra F A]

private theorem extend_first (q y : A) (s : Set A)
    (h : ∀ x ∈ s, q * x * y = q * y * x) :
    ∀ x ∈ Submodule.span F s, q * x * y = q * y * x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem v hv => exact h _ hv
  | zero => rw [mul_zero,zero_mul,mul_zero]
  | add u v _ _ hu hv => rw [mul_add,add_mul,mul_add,hu,hv]
  | smul c u _ hu => rw [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,hu,Algebra.mul_smul_comm]

private theorem on_span (q : A) (s : Set A) :
    (∀ x ∈ Submodule.span F s, ∀ y ∈ Submodule.span F s, q * x * y = q * y * x) ↔
      ∀ x ∈ s, ∀ y ∈ s, q * x * y = q * y * x := by
  constructor
  · exact fun h x hx y hy => h x (Submodule.subset_span hx) y (Submodule.subset_span hy)
  intro h x hx y hy
  apply extend_first q y s _ x hx
  intro u hu
  exact (extend_first q u s (fun w hw => (h u hu w hw).symm) y hy).symm

variable {K H V : Type} [Field K] [Group H] [AddCommGroup V] [Module K V]
    (r : End K V → A) (ρ : ProjectiveRight K H V)
    (hm : ∀ x y, r (x*y) = r x * r y) (h1 : r 1 = 1)

def Scaled (g : H) (X : A) := ∃ a : Kˣ, r ((a : K) • (ρ.act g).toLinearMap) = X

include h1 in
private theorem scaled_one : Scaled r ρ 1 1 := by
  obtain ⟨c,hc⟩ := identity_lift ρ
  refine ⟨c⁻¹,?_⟩
  rw [hc,← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul,h1]

include hm in
private theorem scaled_mul {x y : H} {X Y : A}
    (hx : Scaled r ρ x X) (hy : Scaled r ρ y Y) : Scaled r ρ (y*x) (X*Y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,hc⟩ := product_lift ρ y x
  refine ⟨a*b*c⁻¹,?_⟩
  rw [hc,← mul_smul,← Units.val_mul,inv_mul_cancel_right,Units.val_mul,mul_smul,
    ← hm,Algebra.smul_mul_assoc,Algebra.mul_smul_comm]

variable (s : List H) (M : List A)
    (sound : ∀ X ∈ M, ∃ g ∈ s, Scaled r ρ g X)
    (full : ∀ g ∈ s, ∃ X ∈ M, Scaled r ρ g X)

include hm h1 sound in
private theorem products_sound :
    ∀ X ∈ Submonoid.closure {X | X ∈ M}, ∃ g ∈ listGroup s, Scaled r ρ g X := by
  let W : Submonoid A := {
    carrier := {X | ∃ g ∈ listGroup s, Scaled r ρ g X}
    one_mem' := ⟨1, (listGroup s).one_mem, scaled_one r ρ h1⟩
    mul_mem' := by
      rintro _ _ ⟨x,hx,hX⟩ ⟨y,hy,hY⟩
      exact ⟨y*x, (listGroup s).mul_mem hy hx, scaled_mul r ρ hm hX hY⟩ }
  have h : Submonoid.closure {X | X ∈ M} ≤ W := by
    apply Submonoid.closure_le.mpr
    intro X hX
    obtain ⟨x,hx,h⟩ := sound X hX
    exact ⟨x,Subgroup.subset_closure hx,h⟩
  exact fun _ hX => h hX

include hm h1 full in
private theorem products_full [Finite H] :
    ∀ g ∈ listGroup s, ∃ X ∈ Submonoid.closure {X | X ∈ M}, Scaled r ρ g X := by
  let U := Submonoid.closure {X | X ∈ M}
  let W : Submonoid H := {
    carrier := {g | ∃ X ∈ U, Scaled r ρ g X}
    one_mem' := ⟨1,U.one_mem,scaled_one r ρ h1⟩
    mul_mem' := by
      rintro _ _ ⟨X,hX,hx⟩ ⟨Y,hY,hy⟩
      exact ⟨Y*X,U.mul_mem hY hX,scaled_mul r ρ hm hy hx⟩ }
  have h : (listGroup s).toSubmonoid ≤ W := by
    rw [listGroup,Subgroup.closure_toSubmonoid_of_finite]
    apply Submonoid.closure_le.mpr
    intro x hx
    obtain ⟨X,hX,h⟩ := full x hx
    exact ⟨X,Submonoid.subset_closure hX,h⟩
  exact fun _ hx => h hx

variable (hi : Function.Injective r)

include hi hm in
private theorem products_iff (S : Subgroup H) (L : Set A)
    (hs : ∀ X ∈ L, ∃ g ∈ S, Scaled r ρ g X)
    (hf : ∀ g ∈ S, ∃ X ∈ L, Scaled r ρ g X) (E : End K V) :
    (∀ X ∈ L, ∀ Y ∈ L, r E * X * Y = r E * Y * X) ↔
      ∀ x ∈ S, ∀ y ∈ S, E * (ρ.act x).toLinearMap * (ρ.act y).toLinearMap =
        E * (ρ.act y).toLinearMap * (ρ.act x).toLinearMap := by
  constructor
  · intro h x hx y hy
    obtain ⟨X,hX,a,rfl⟩ := hf x hx
    obtain ⟨Y,hY,b,rfl⟩ := hf y hy
    exact (read_products r hi hm E _ _ a b).mp (h _ hX _ hY)
  intro h X hX Y hY
  obtain ⟨x,hx,a,rfl⟩ := hs X hX
  obtain ⟨y,hy,b,rfl⟩ := hs Y hY
  exact (read_products r hi hm E _ _ a b).mpr (h _ hx _ hy)

include hm h1 hi sound full in
theorem equalizer_generated [Finite H] [DecidableEq F] [FiniteDimensional F A]
    (c : Coordinates F A) (b L : List A) (hb : ∀ X, X ∈ rowSpan F b ↔ ∃ E, r E = X)
    (hL : Covers r ρ (listGroup s) L) :
    equalizer c b (GI.Vector.Affine.Matrix.adjoin c M) = equalizer c b L := by
  apply Pivots.equal
  change rowSpan F (equalizer c b (GI.Vector.Affine.Matrix.adjoin c M)) = rowSpan F (equalizer c b L)
  ext X
  rw [equalizer_spec,equalizer_spec]
  refine and_congr_right fun hx => ?_
  obtain ⟨E,rfl⟩ := (hb X).mp hx
  erw [← on_span (F := F) (r E) {X | X ∈ GI.Vector.Affine.Matrix.adjoin c M}]
  change (∀ X ∈ rowSpan F (GI.Vector.Affine.Matrix.adjoin c M),
    ∀ Y ∈ rowSpan F (GI.Vector.Affine.Matrix.adjoin c M), _) ↔ _
  rw [GI.Vector.Affine.Matrix.adjoin_span,Algebra.adjoin_eq_span,on_span]
  exact (products_iff r ρ hm hi (listGroup s) _
    (products_sound r ρ hm h1 s M sound) (products_full r ρ hm h1 s M full) E).trans
    (products_iff r ρ hm hi (listGroup s) {X | X ∈ L} hL.1 hL.2 E).symm

end GI.FiniteAlgebra.Partial
