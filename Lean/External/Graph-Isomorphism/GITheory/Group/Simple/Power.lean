module

public import GITheory.Group.Simple.Minimal

@[expose] public section

/-!
# Nonabelian minimal normal subgroups are powers of a simple group

A maximal proper normal subgroup gives one simple quotient. All
conjugates of the quotient map together separate the elements. The
set of distinct kernels indexes a direct product, because equal
kernels are precisely the diagonal identifications.
-/

namespace GI

universe u v w

namespace Simple

variable {G : Type u} [Group G] {ι : Type v} {T : Type w} [Group T]

theorem power_of_separating [Finite ι] [Nonempty ι] [IsSimpleGroup T] [Group.IsPerfect T]
    (p : ι → G →* T) (hp : ∀ i, Function.Surjective (p i))
    (hsep : ∀ x, (∀ i, p i x = 1) → x = 1) :
    ∃ κ : Type u, Finite κ ∧ Nonempty κ ∧ Nonempty (G ≃* (κ → T)) := by
  let k := fun i => (p i).ker
  let κ := Set.range k
  have : Finite κ := (Set.finite_range k).to_subtype
  have : Nonempty κ := Nonempty.map (Set.rangeFactorization k) inferInstance
  choose r hr using (Set.rangeFactorization_surjective (f := k))
  let q := fun a : κ => p (r a)
  have he (a : κ) : (q a).ker = a.val := congrArg Subtype.val (hr a)
  have hinj : Function.Injective (MonoidHom.pi q) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    apply Subgroup.mem_bot.mpr
    apply hsep
    intro i
    have hy : x ∈ (q (Set.rangeFactorization k i)).ker :=
      congrFun (MonoidHom.mem_ker.mp hx) (Set.rangeFactorization k i)
    rw [he] at hy
    exact hy
  have hsurj : Function.Surjective (MonoidHom.pi q) := by
    intro z
    have hd : Function.Injective (fun i => (q i).ker) := by
      intro i j h
      exact Subtype.ext ((he i).symm.trans (h.trans (he j)))
    obtain ⟨x, hx⟩ := independent q Set.univ Set.finite_univ (fun _ _ => inferInstance)
      (fun _ _ => inferInstance) (fun a _ => hp (r a)) hd.injOn z
    exact ⟨x, funext (fun i => hx i (Set.mem_univ _))⟩
  exact ⟨κ, inferInstance, inferInstance, ⟨MulEquiv.ofBijective _ ⟨hinj, hsurj⟩⟩⟩

end Simple

namespace MinimalNormal

variable {G : Type u} [Group G] {M : Subgroup G} [M.Normal]

def conjugate {T : Type*} [Group T] (p : M →* T) (g : G) : M →* T :=
  p.comp (MulAut.conjNormal g).toMonoidHom

theorem conjugate_surjective {T : Type*} [Group T] (p : M →* T)
    (hp : Function.Surjective p) (g : G) : Function.Surjective (conjugate p g) :=
  hp.comp (MulAut.conjNormal g).surjective

theorem quotient_nonabelian (h : MinimalNormal M) (hna : ¬ IsMulCommutative M)
    {T : Type*} [Group T] [Nontrivial T] (p : M →* T) (hp : Function.Surjective p) :
    ¬ IsMulCommutative T := by
  intro hab
  apply hna
  apply isMulCommutative_iff.mpr
  intro x y
  apply mul_inv_eq_one.mp
  apply h.separates p hp
  intro g
  change conjugate p g _ = _
  rw [map_mul, map_inv, map_mul, map_mul, (isMulCommutative_iff.mp hab (conjugate p g x)), mul_inv_cancel]

/-- Existence of the product representation is purely elementary.
A chosen presentation can have a large number of elements. -/
theorem power [Finite G] (h : MinimalNormal M) (hna : ¬ IsMulCommutative M) :
    ∃ (T : Type u) (_ : Group T), Finite T ∧ IsSimpleGroup T ∧ Group.IsPerfect T ∧
      ∃ ι : Type u, Finite ι ∧ Nonempty ι ∧ Nonempty (M ≃* (ι → T)) := by
  have : Nontrivial M := M.nontrivial_iff_ne_bot.mpr h.nontrivial
  obtain ⟨N, hN, hs⟩ := exists_simple_quotient M
  let p := QuotientGroup.mk' N
  have hp := QuotientGroup.mk'_surjective N
  have hf := Simple.perfect_of_nonabelian (h.quotient_nonabelian hna p hp)
  exact ⟨M ⧸ N, inferInstance, inferInstance, hs, hf,
    Simple.power_of_separating (conjugate p) (conjugate_surjective p hp) (h.separates p hp)⟩

end MinimalNormal

end GI
