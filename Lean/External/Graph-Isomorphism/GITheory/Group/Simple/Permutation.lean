module

public import GITheory.Group.Simple.Factors

@[expose] public section

/-!
# Automorphisms permute the factors

An automorphism sends a coordinate subgroup to another one. The
centralizers of these subgroups then transport the kernels of the
matching projections. No description of the outer automorphism
group is needed for this permutation action.
-/

namespace GI.Simple

variable {ι T : Type*} [Group T]

def Moves (e : MulAut (ι → T)) (i j : ι) : Prop :=
  ∀ g, g ∈ factor T i ↔ e g ∈ factor T j

namespace Moves

variable {e d : MulAut (ι → T)} {i j k : ι}

theorem symm (h : Moves e i j) : Moves e.symm j i := by
  intro g
  simpa using (h (e.symm g)).symm

theorem mul (h : Moves e i j) (h' : Moves d j k) : Moves (d * e) i k :=
  fun g => (h g).trans (h' (e g))

theorem unique [Nontrivial T] (h : Moves e i j) (h' : Moves e i k) : j = k := by
  apply (factor_le_iff (T := T) j k).mp
  intro g hg
  obtain ⟨a, rfl⟩ := e.surjective g
  exact (h' a).mp ((h a).mpr hg)

theorem at_one [IsSimpleGroup T] [Group.IsPerfect T] (h : Moves e i j) (g : ι → T) :
    g i = 1 → e g j = 1 := by
  rw [← factor_centralizer, ← factor_centralizer, Subgroup.mem_centralizer_iff,
    Subgroup.mem_centralizer_iff]
  intro hg y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, hg x ((h x).mpr hy)]

theorem coordinate_eq [IsSimpleGroup T] [Group.IsPerfect T] (h : Moves e i j)
    (x y : ι → T) (he : x i = y i) : e x j = e y j := by
  have hxy := h.at_one (x * y⁻¹) (by simp [he])
  simpa [mul_inv_eq_one] using hxy

end Moves

theorem factor_nontrivial_at {i : ι} {g : ι → T} (hg : g ∈ factor T i)
    (hne : g ≠ 1) : g i ≠ 1 :=
  fun he => hne (factor_ext hg (factor T i).one_mem he)

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem exists_moves (e : MulAut (ι → T)) (i : ι) : ∃ j, Moves e i j := by
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  obtain ⟨g, hg, hgi⟩ := factor_value i t
  have hne : e g ≠ 1 := (map_ne_one_iff e e.injective).mpr
    (fun he => ht (hgi.symm.trans (congrFun he i)))
  obtain ⟨j, hj⟩ : ∃ j, e g j ≠ 1 := by
    by_contra! h
    exact hne (funext h)
  let D := (factor T i).comap e.symm.toMonoidHom
  have hd : e g ∈ D := by
    change e.symm (e g) ∈ factor T i
    rwa [e.symm_apply_apply]
  have hjd := factor_le_of_nontrivial D hd hj
  obtain ⟨y, hy, hyj⟩ := factor_value j t
  have hne' : e.symm y ≠ 1 := (map_ne_one_iff e.symm e.symm.injective).mpr
    (fun he => ht (hyj.symm.trans (congrFun he j)))
  have hi := factor_nontrivial_at (show e.symm y ∈ factor T i from hjd hy) hne'
  let K := (factor T j).comap e.toMonoidHom
  have hk : e.symm y ∈ K := by
    change e (e.symm y) ∈ factor T j
    rwa [e.apply_symm_apply]
  have hik := factor_le_of_nontrivial K hk hi
  refine ⟨j, fun x => ⟨fun hx => hik hx, fun hx => ?_⟩⟩
  simpa using (show e.symm (e x) ∈ factor T i from hjd hx)

/-- The ordinary left permutation representation of automorphisms on
the displayed factors. -/
noncomputable def factorPerm : MulAut (ι → T) →* Equiv.Perm ι where
  toFun e :=
    { toFun := fun i => (exists_moves e i).choose
      invFun := fun j => (exists_moves e.symm j).choose
      left_inv := fun i => (exists_moves e.symm _).choose_spec.unique
        (exists_moves e i).choose_spec.symm
      right_inv := fun j => (exists_moves e _).choose_spec.unique
        (exists_moves e.symm j).choose_spec.symm }
  map_one' := by
    ext i
    exact (exists_moves 1 i).choose_spec.unique (fun _ => Iff.rfl)
  map_mul' d e := by
    ext i
    exact (exists_moves (d * e) i).choose_spec.unique
      ((exists_moves e i).choose_spec.mul (exists_moves d _).choose_spec)

theorem moves_factorPerm (e : MulAut (ι → T)) (i : ι) : Moves e i (factorPerm e i) :=
  (exists_moves e i).choose_spec

theorem factorPerm_conj (g : ι → T) : factorPerm (MulAut.conj g) = 1 := by
  ext i
  apply (moves_factorPerm (MulAut.conj g) i).unique
  intro x
  exact Subgroup.mem_normalizer_iff.mp
    (show g ∈ Subgroup.normalizer (factor T i) by
      rw [Subgroup.normalizer_eq_top_iff.mpr (supported_normal _)]
      exact Subgroup.mem_top _) x

end GI.Simple
