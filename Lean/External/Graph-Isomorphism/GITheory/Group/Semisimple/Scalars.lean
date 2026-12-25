module

public import GITheory.Group.Semisimple.Frobenius

@[expose] public section

/-!
# Permutation degree and field size

If the conjugates of the additive group of a finite field realize
all the `r`-th power scalars, the field has at most `r * d` elements
in a faithful permutation group of degree `d`. A standard rank-one
root subgroup realizes all squares.
-/

namespace GI

variable (T F : Type*) [Group T] [Field F]

/-- Additive root elements and the available scalar conjugations.
The conjugators need not form a subgroup. -/
def PowerScalars (r : ℕ) : Prop :=
  ∃ u : F → T, Function.Injective u ∧ (∀ x y, u (x+y) = u x * u y) ∧
    ∀ c : Fˣ, ∃ t : T, ∀ x, t * u x = u ((c : F)^r * x) * t

variable {T F} {r d : ℕ} [Finite F]

omit [Finite F] in
theorem PowerScalars.map {G : Type*} [Group G] (h : PowerScalars T F r)
    (p : T →* G) (hp : Function.Injective p) : PowerScalars G F r := by
  obtain ⟨u,hu,ha,ht⟩ := h
  refine ⟨p ∘ u, hp.comp hu, fun x y => ?_, fun c => ?_⟩
  · simp [ha]
  · obtain ⟨t,hc⟩ := ht c
    exact ⟨p t, fun x => by simp [← map_mul,hc]⟩

theorem EmbedsSym.field_size (h : EmbedsSym d T) (s : PowerScalars T F r)
    (hr : 0 < r) : Nat.card F ≤ r * d := by
  obtain ⟨u,hu,ha,ht⟩ := s
  let v : Multiplicative F →* T :=
    MonoidHom.mk' (fun a => u a.toAdd) (fun _ _ => ha _ _)
  have hv : Function.Injective v := hu.comp Multiplicative.toAdd.injective
  let z : Fˣ →* Fˣ := powMonoidHom r
  let e (i : z.range) : MulAut (Multiplicative F) :=
    AddEquiv.toMultiplicative (LinearEquiv.smulOfUnit (M := F) i.val).toAddEquiv
  have he (i : z.range) (a : Multiplicative F) :
      (e i a).toAdd = (i.val : F) * a.toAdd := rfl
  have hx (i : z.range) : ∃ t : T, ∀ a, t * v a = v (e i a) * t := by
    obtain ⟨c,hc⟩ := i.property
    obtain ⟨t,hc'⟩ := ht c
    refine ⟨t, fun a => ?_⟩
    change t * u a.toAdd = u (e i a).toAdd * t
    rw [he,← hc,show z c = c^r from rfl,Units.val_pow_eq_pow_val]
    exact hc' _
  choose t ht' using hx
  have he' (i j : z.range) (hij : i ≠ j) (a : Multiplicative F)
      (heq : e i a = e j a) : a = 1 := by
    apply Multiplicative.toAdd.injective
    change a.toAdd = 0
    by_contra hn
    have hm := congrArg Multiplicative.toAdd heq
    rw [he,he] at hm
    exact hij (Subtype.ext (Units.ext (mul_right_cancel₀ hn hm)))
  have hlt := h.root_lt v hv e t ht' he'
  have hn := z.ker.card_mul_index
  rw [Subgroup.index_ker,Nat.card_units] at hn
  have hk : Nat.card z.ker ≤ r :=
    (IsCyclic.card_powMonoidHom_ker Fˣ r).le.trans (Nat.gcd_le_right _ hr)
  have hk' := (Nat.mul_le_mul_right (Nat.card z.range) hk).trans_lt
    (Nat.mul_lt_mul_of_pos_left hlt hr)
  omega

end GI
