module

public import GITheory.Group.Wilson.Group

@[expose] public section

/-!
# Degree and order estimates for the large Ree model

The torus calculation bounds the field in every faithful action.
At the smallest parameter the dimension alone gives an absolute
bound for every subgroup and quotient.
-/

namespace GI.Wilson

universe u v
variable {F : Type v} [Field F] [Finite F] [CharP F 2] (τ : F ≃+* F)
  {K : Subgroup (Ambient F)} {T : Type u} [Group T] {d m : ℕ}

omit [CharP F 2] in
theorem finite (K : Subgroup (Ambient F)) : Finite K :=
  Finite.of_injective (fun g : K => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))

omit [CharP F 2] in
theorem order (p : K →* T) (hp : Function.Surjective p) :
    Nat.card T ≤ Nat.card F ^ 676 := by
  have hn : Module.finrank F (Space F) = 26 := (Module.finrank_pi F).trans points
  rw [show 676 = 1 * 26^2 by decide]
  exact Chevalley.order p hp hn.le (pow_one (Nat.card F)).symm.le

theorem power : PowerScalars (group τ) F 2 :=
  ((root τ).subgroup (K := group τ) (long_mem τ) (fun c => torus_mem τ c c⁻¹)).power

theorem quotient_power (h : ⁅group τ,group τ⁆ ≤ K) (hf : 4 ≤ Nat.card F)
    (p : K →* T) (hk : p.ker ≤ Subgroup.center K) : PowerScalars T F 2 :=
  ((root τ).subgroup (K := K) (fun a => h (long_derived τ hf a))
    (fun c => h (diagonal_derived τ c))).quotient hf p hk

omit [Field F] [Finite F] [CharP F 2] in
theorem field_cases (hc : Nat.card F = 2^(2*m+1)) : Nat.card F = 2 ∨ 4 ≤ Nat.card F := by
  rw [hc]
  by_cases hm : m = 0
  · left; simp [hm]
  · right; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2*m+1)

theorem quotient_bound (h : ⁅group τ,group τ⁆ ≤ K) (hc : Nat.card F = 2^(2*m+1))
    (p : K →* T) (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center K) :
    Simple.BoundedRoot.{u,v} T 676 := by
  rcases field_cases hc with h₂ | hf
  · exact .of_small (h₂ ▸ order p hp)
  · exact .of_field (quotient_power τ h hf p hk) (order p hp)

noncomputable def standard (m : ℕ) :=
  group (iterateFrobeniusEquiv (GaloisField 2 (2*m+1)) 2 (m+1))

theorem standard_root (m : ℕ) :
    PowerScalars (standard m) (GaloisField 2 (2*m+1)) 2 := power _

theorem standard_bound (m : ℕ) : Simple.BoundedRoot.{0,0} (standard m) 676 :=
  .of_field (standard_root m) (order (MonoidHom.id _) Function.surjective_id)

theorem standard_degree (hd : EmbedsSym d (standard m)) :
    2^(2*m+1) ≤ 2*d ∧ Nat.card (standard m) ≤ (2*d)^676 := by
  have hf := hd.field_size (standard_root m) (by decide)
  have h (n : ℕ) : Nat.card (GaloisField 2 (2*m+1)) ^ n ≤ (2*d)^n := Nat.pow_le_pow_left hf n
  exact ⟨(GaloisField.card 2 (2*m+1) (by omega)).symm.le.trans hf,
    (order (K := standard m) (MonoidHom.id _) Function.surjective_id).trans (h 676)⟩

end GI.Wilson

namespace GI.Simple

universe u v
variable {T : Type u} [Group T] {d : ℕ}

/-- Both the full generated group and subgroups above its derived
group are included, followed by a central quotient. -/
def LargeRee (T : Type u) [Group T] : Prop :=
  ∃ (m : ℕ) (F : Type v) (_ : Field F) (_ : CharP F 2) (_ : Finite F),
    Nat.card F = 2^(2*m+1) ∧
    let H := Wilson.group (iterateFrobeniusEquiv F 2 (m+1))
    ∃ K : Subgroup (Wilson.Ambient F), ⁅H,H⁆ ≤ K ∧ K ≤ H ∧
    ∃ p : K →* T, Function.Surjective p ∧ p.ker ≤ Subgroup.center K

theorem LargeRee.bounded (h : LargeRee.{u,v} T) : BoundedRoot.{u,v} T 676 := by
  obtain ⟨m,F,_,_,_,hc,K,hK,_,p,hp,hk⟩ := h
  exact Wilson.quotient_bound _ hK hc p hp hk

theorem LargeRee.order [Finite T] [Nontrivial T] (h : LargeRee.{u,v} T) (hd : EmbedsSym d T) :
    Nat.card T ≤ d^1352 := by
  rw [show 1352 = 2 * 676 by decide]
  exact h.bounded.order hd

end GI.Simple
