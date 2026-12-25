module

public import GITheory.Group.Height.Outer.Wilson.Kernel.Action
public import GITheory.Group.Height.Outer.Wilson.Kernel.Layers

@[expose] public section

/-!
# Scalars on the first parameter

Once all characters are fixed, a single torus orbit supplies the
action on the nonzero first parameters. Squares supply the remaining
layer, so the scalar formula applies to every root element. The
second derived subgroup then fixes the first parameter.
-/

noncomputable section

namespace GI.Wilson.RootData

variable {G I F B : Type*} [Group G] [Field F] [Group B]
    {H : Subgroup G} {X : I → Subgroup G} {τ : F ≃+* F}
    (w : RootData H X τ) (ρ : B →* MulAut G)
    (hx : ∀ b i, (X i).map (ρ b).toMonoidHom = X i)
    (ht : ∀ b, H.map (ρ b).toMonoidHom = H)

def param (i : I) (x : X i) : F := ((w.mem i x.val).mp x.property).choose

theorem param_eq (i : I) {y : X i} {a b : F} (hy : y.val = w.x i a b) :
    w.param i y = a := by
  obtain ⟨d,hd⟩ := ((w.mem i y.val).mp y.property).choose_spec
  exact w.first i _ d a b (hd.trans hy)

include hx in
theorem on_root (i : I) (u : B) (a b : F) : ∃ c d, ρ u (w.x i a b) = w.x i c d := by
  have hm : ρ u (w.x i a b) ∈ X i :=
    (hx u i).le (Subgroup.mem_map_of_mem (ρ u).toMonoidHom (w.x_mem i a b))
  obtain ⟨c,d,he⟩ := (w.mem i _).mp hm
  exact ⟨c,d,he.symm⟩

variable [CharP F 2]

include hx in
theorem on_second (i : I) (u : B) (b : F) : ∃ d, ρ u (w.x i 0 b) = w.x i 0 d := by
  obtain ⟨a,ha⟩ := w.square_hit i b
  obtain ⟨c,d,he⟩ := w.on_root ρ hx i u a 0
  exact ⟨c * τ c,by rw [← ha,map_pow,he,w.square]⟩

variable [Finite F]

include hx ht

theorem derived_scalar (i : I) (u : B) (hu : u ∈ Subgroup.derivedSeries B 1) :
    ∃ c : F, ∀ a b, ∃ d, ρ u (w.x i a b) = w.x i (a*c) d := by
  obtain ⟨c,e,he⟩ := w.on_root ρ hx i u 1 0
  refine ⟨c,fun a b => ?_⟩
  obtain ⟨d,hd⟩ := w.on_second ρ hx i u b
  by_cases ha : a = 0
  · exact ⟨d,by rw [ha,zero_mul,hd]⟩
  obtain ⟨h,hh⟩ := w.onto i (Units.mk0 a ha)
  let k := via ρ H ht u h
  have hk : w.χ i k = Units.mk0 a ha := (w.derived_character ρ hx ht i u hu h).trans hh
  have hs := w.scale i h 1 0
  rw [hh,Units.val_mk0,mul_one,mul_zero] at hs
  have ht' : ρ u (w.x i a 0) = w.x i (a*c) (a*τ a*e) := by
    rw [← hs,map_mul,map_mul,map_inv,he]
    change k.val * w.x i c e * k.val⁻¹ = _
    rw [w.scale,hk,Units.val_mk0]
  exact ⟨a*τ a*e+d,by
    rw [← w.split i a b,map_mul,ht',hd,w.mul,add_zero,map_zero,mul_zero,add_zero]⟩

theorem derived_param (i : I) (u : B) (hu : u ∈ Subgroup.derivedSeries B 2) (x : X i) :
    w.param i (via ρ (X i) (fun b => hx b i) u x) = w.param i x := by
  let r := via ρ (X i) (fun b => hx b i)
  refine observe r (w.param i) (d := 1) ?_ u hu x
  intro v hv z hz y
  obtain ⟨c,hc⟩ := w.derived_scalar ρ hx ht i v hv
  obtain ⟨d,hd⟩ := w.derived_scalar ρ hx ht i z hz
  obtain ⟨a,b,he⟩ := (w.mem i y.val).mp y.property
  obtain ⟨p,hp⟩ := hc a b
  obtain ⟨q,hq⟩ := hd a b
  obtain ⟨j,hj⟩ := hc (a*d) q
  obtain ⟨k,hk⟩ := hd (a*c) p
  have h₁ : (r v (r z y)).val = w.x i (a*d*c) j := by
    change ρ v (ρ z y.val) = _
    rw [← he,hq,hj]
  have h₂ : (r z (r v y)).val = w.x i (a*c*d) k := by
    change ρ z (ρ v y.val) = _
    rw [← he,hp,hk]
  rw [w.param_eq i h₁,w.param_eq i h₂,mul_assoc,mul_comm d,mul_assoc]

theorem derived_lift (i : I) (u : B) (hu : u ∈ Subgroup.derivedSeries B 2) (a b : F) :
    ∃ d, ρ u (w.x i a b) = w.x i a d := by
  let x : X i := ⟨w.x i a b,w.x_mem i a b⟩
  obtain ⟨c,d,he⟩ := w.on_root ρ hx i u a b
  have hp := w.derived_param ρ hx ht i u hu x
  have he' : (via ρ (X i) (fun b => hx b i) u x).val = w.x i c d := he
  rw [w.param_eq i he',w.param_eq i (show x.val = w.x i a b from rfl)] at hp
  exact ⟨d,by rw [he,hp]⟩

end GI.Wilson.RootData

end
