module

public import GITheory.Group.Geck.Intertwine

@[expose] public section

/-!
# Field and order bounds for groups given by integral root data

The matrix dimension is the number of roots plus the size of the
base. A central quotient can be taken without changing the field
estimate. No assumption of simplicity is needed.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {i : b.support}

universe u v w
variable (h : Long P i) (E : Type w) [Field E]

def transport : (Model i E ≃ₗ[E] Model i E) →* ((Index b → E) ≃ₗ[E] (Index b → E)) :=
  let e := coordinates h E
  MonoidHom.mk' (fun g => (e.trans g).trans e.symm) (by
    intro g t
    apply LinearEquiv.ext
    intro x
    simp only [LinearEquiv.trans_apply,mul_apply_eq_comp,LinearEquiv.apply_symm_apply])

theorem transport_apply (g : Model i E ≃ₗ[E] Model i E) (x : Index b → E) :
    transport h E g x = (coordinates h E).symm (g (coordinates h E x)) := rfl

theorem transport_injective : Function.Injective (transport h E) := by
  intro g t he
  apply LinearEquiv.ext
  intro x
  obtain ⟨x,rfl⟩ := (coordinates h E).surjective x
  apply (coordinates h E).symm.injective
  exact congrArg (fun f : (Index b → E) ≃ₗ[E] (Index b → E) => f x) he

variable [Fintype ι] [P.IsReduced] {E}

theorem transport_upper (a : E) :
    transport h E (Chevalley.upper (cartan i E) (Pairs i E) a) = positive i a := by
  apply LinearEquiv.ext
  intro x
  rw [transport_apply,← upper,LinearEquiv.symm_apply_apply]

theorem transport_lower (a : E) :
    transport h E (Chevalley.lower (cartan i E) (Pairs i E) a) = negative i a := by
  apply LinearEquiv.ext
  intro x
  rw [transport_apply,← lower_chart,LinearEquiv.symm_apply_apply]

variable {T : Type u} [Group T]

omit [P.IsReduced] in
theorem dimension (b : P.Base) (E : Type*) [Field E] :
    Module.finrank E (Index b → E) = b.support.card + Nat.card ι := by
  simp [Index,Fintype.card_sum,Nat.card_eq_fintype_card]

theorem split_power [Nonempty ι] (p : group b E →* T)
    (hk : p.ker ≤ Subgroup.center (group b E)) : PowerScalars T E 2 := by
  obtain ⟨i,h⟩ := long_simple b
  apply Chevalley.power (cartan i E) (RingHom.id E) (transport h E) (transport_injective h E)
    _ _ p hk
  · intro a; rw [transport_upper]; exact positive_mem _ _
  · intro a; rw [transport_lower]; exact negative_mem _ _

theorem split_bound [Finite E] [Nonempty ι] (p : group b E →* T)
    (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center (group b E)) :
    Simple.BoundedRoot.{u,w} T ((b.support.card + Nat.card ι)^2) := by
  have ho := Chevalley.order p hp (dimension b E).le (pow_one (Nat.card E)).symm.le
  rw [one_mul] at ho
  exact .of_field (split_power p hk) ho

theorem split_degree [Finite E] [Nonempty ι] [Finite T] [Nontrivial T] {d : ℕ}
    (p : group b E →* T) (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center (group b E))
    (hd : EmbedsSym d T) :
    Nat.card E ≤ 2*d ∧ Nat.card T ≤ d^(2*(b.support.card + Nat.card ι)^2) :=
  ⟨hd.field_size (split_power p hk) (by decide),(split_bound p hp hk).order hd⟩

end GI.Geck
end
