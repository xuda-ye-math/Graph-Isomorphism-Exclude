module

public import GITheory.Group.Linear.Orbit.Action

@[expose] public section

/-!
# Linear tests are constant along fundamental circuits

A linear operator acting by zero or one on the whole orbit cannot
separate a vector from a basis vector essential to its expansion.
This remains true after any change of coordinates by the group.
-/

namespace GI.Linear.Scan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)} {x : V}

def action (H : Subgroup (V ≃ₗ[K] V)) : RightAction H V where
  act y g := g.val.symm y
  act_one _ := rfl
  act_mul _ _ _ := rfl

def Test (H : Subgroup (V ≃ₗ[K] V)) (x : V) (T : V →ₗ[K] V) : Prop :=
  ∀ y ∈ orbit H x, T y = 0 ∨ T y = y

def same (H : Subgroup (V ≃ₗ[K] V)) (x : V) : Setoid V where
  r y z := ∀ T, Test H x T → (T y = y ↔ T z = z)
  iseqv := ⟨fun _ _ _ => Iff.rfl,fun h T ht => (h T ht).symm,
    fun h k T ht => (h T ht).trans (k T ht)⟩

theorem invariant : (action H).Invariant (same H x) := by
  intro y z he g T ht
  let e := g.val
  let U := e.toLinearMap.comp (T.comp e.symm.toLinearMap)
  have hu : Test H x U := by
    intro a ha
    change e (T (e.symm a)) = 0 ∨ e (T (e.symm a)) = a
    rcases ht _ (orbit_move g⁻¹ ha) with hh | hh
    · left
      rw [show T (e.symm a) = 0 from hh,map_zero]
    right
    rw [show T (e.symm a) = e.symm a from hh,LinearEquiv.apply_symm_apply]
  have hf (a : V) : U a = a ↔ T ((action H).act a g) = (action H).act a g :=
    e.toEquiv.eq_symm_apply.symm
  exact (hf _).symm.trans ((he U hu).trans (hf _))

variable {S : Finset V} {b y : V} {T : V →ₗ[K] V}

theorem Test.complement (ht : Test H x T) : Test H x (LinearMap.id - T) := by
  intro a ha
  change a - T a = 0 ∨ a - T a = a
  rcases ht _ ha with he|he <;> simp [he]

theorem Test.essential (ht : Test H x T) (hs : ∀ a ∈ S, a ∈ orbit H x)
    (hy : y ∈ Submodule.span K (S : Set V))
    (he : y ∉ Submodule.span K ((S : Set V) \ {b})) (hf : T y = y) (hb : T b = 0) :
    False := by
  have hl : Submodule.span K (S : Set V) ≤
      (Submodule.span K ((S : Set V) \ {b})).comap T := by
    apply Submodule.span_le.mpr
    intro a ha
    change T a ∈ Submodule.span K ((S : Set V) \ {b})
    by_cases h : a = b
    · rw [h,hb]
      exact Submodule.zero_mem _
    rcases ht a (hs a ha) with hh|hh
    · rw [hh]
      exact Submodule.zero_mem _
    rw [hh]
    exact Submodule.subset_span ⟨ha,h⟩
  exact he (hf ▸ (show T y ∈ Submodule.span K ((S : Set V) \ {b}) from hl hy))

theorem same_of_essential (hs : ∀ a ∈ S, a ∈ orbit H x)
    (hsp : Submodule.span K (S : Set V) = ⊤)
    (hy : y ∈ orbit H x) (hb : b ∈ S) (he : y ∉ Submodule.span K ((S : Set V) \ {b})) :
    same H x y b := by
  intro T ht
  have hm : y ∈ Submodule.span K (S : Set V) := hsp.symm ▸ Submodule.mem_top
  constructor
  · intro hf
    exact (ht b (hs b hb)).resolve_left (ht.essential hs hm he hf)
  intro hf
  apply (ht y hy).resolve_left
  intro hz
  exact ht.complement.essential hs hm he (by
    change y - T y = y
    rw [hz,sub_zero]) (sub_eq_zero.mpr hf.symm)

end GI.Linear.Scan
