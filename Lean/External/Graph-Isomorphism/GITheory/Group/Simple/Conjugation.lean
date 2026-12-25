module

public import GITheory.Group.Simple.Outer

@[expose] public section

/-!
# Descent to the permutation of factor indices

The action of an ambient group by conjugation on a normal simple
power has kernel the centralizer. Inner automorphisms lift through
the normal subgroup itself. A simple quotient killing both subgroups
therefore factors through the permutation of factors as soon as the
outer automorphism group of that one simple type is solvable.
-/

namespace GI.Simple

variable {G H T S ι X : Type*} [Group G] [Group H] [Group T] [Group S]
  {M : Subgroup G} [M.Normal]

def conjugation (e : M ≃* H) : G →* MulAut H :=
  (MulAut.congr e).toMonoidHom.comp MulAut.conjNormal

theorem conjugation_apply (e : M ≃* H) (g : G) (y : H) :
    conjugation e g y = e (MulAut.conjNormal g (e.symm y)) := rfl

theorem conjugation_inner (e : M ≃* H) (x : M) :
    conjugation e x.val = MulAut.conj (e x) := by
  apply MulEquiv.ext
  intro y
  rw [conjugation_apply, MulAut.conjNormal_val]
  simp [MulAut.conj_apply]

theorem conjugation_kernel (e : M ≃* H) :
    (conjugation e).ker = Subgroup.centralizer (M : Set G) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
  have he : conjugation e g = 1 ↔ (MulAut.conjNormal g : MulAut M) = 1 := by
    exact map_eq_one_iff (MulAut.congr e) (MulAut.congr e).injective
  rw [he]
  constructor
  · intro h x hx
    have h' := congrArg (fun a : MulAut M => (a ⟨x, hx⟩).val) h
    change g * x * g⁻¹ = x at h'
    exact (mul_inv_eq_iff_eq_mul.mp h').symm
  · intro h
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, ← h _ x.property, mul_inv_cancel_right]
    rfl

theorem kill_inner (e : M ≃* H) (p : G →* T) (hm : M ≤ p.ker)
    (hc : Subgroup.centralizer (M : Set G) ≤ p.ker)
    (g : G) (h : conjugation e g ∈ inner H) : p g = 1 := by
  obtain ⟨a, ha⟩ := h
  let x := e.symm a
  have he : conjugation e x.val = conjugation e g := by
    rw [conjugation_inner, show e x = a from e.apply_symm_apply a]
    exact ha
  have hk : g * x.val⁻¹ ∈ (conjugation e).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  rw [conjugation_kernel] at hk
  have hz := MonoidHom.mem_ker.mp (hc hk)
  rwa [map_mul, map_inv, MonoidHom.mem_ker.mp (hm x.property), inv_one, mul_one] at hz

/-- The action of the simple power on the original domain. -/
def powerAction (ρ : RightAction G X) (e : M ≃* H) : RightAction H X :=
  (ρ.comap M.subtype).comap e.symm.toMonoidHom

omit [M.Normal] in
theorem power_transitive {ρ : RightAction G X} (e : M ≃* H)
    (ht : (ρ.comap M.subtype).Transitive) : (powerAction ρ e).Transitive := by
  intro x y
  obtain ⟨m, hm⟩ := ht x y
  exact ⟨e m, by simpa [powerAction] using hm⟩

omit [M.Normal] in
theorem power_faithful {ρ : RightAction G X} (e : M ≃* H)
    (hf : Function.Injective ρ.toPerm) : Function.Injective (powerAction ρ e).toPerm := by
  intro x y h
  have he : ρ.toPerm (e.symm x).val = ρ.toPerm (e.symm y).val := by
    ext a
    simpa [RightAction.toPerm_apply, powerAction] using DFunLike.congr_fun h a
  exact e.symm.injective (Subtype.ext (hf he))

theorem conjugation_intertwines (ρ : RightAction G X) (e : M ≃* (ι → S)) (g : G) :
    Intertwines (powerAction ρ e) (ρ.actEquiv g⁻¹) (conjugation e g) := by
  intro x a
  change ρ.act (ρ.act x (e.symm a).val) g⁻¹ =
    ρ.act (ρ.act x g⁻¹) (e.symm (conjugation e g a)).val
  rw [conjugation_apply, e.symm_apply_apply, MulAut.conjNormal_apply,
    ρ.act_mul, ρ.act_mul, ρ.inv_act]

variable [IsSimpleGroup S] [Group.IsPerfect S] [IsSimpleGroup T] [Group.IsPerfect T]

noncomputable def indexPerm (e : M ≃* (ι → S)) : G →* Equiv.Perm ι :=
  factorPerm.comp (conjugation e)

noncomputable def fixedMap (e : M ≃* (ι → S)) : (indexPerm e).ker →* FixedFactors ι S :=
  ((conjugation e).comp (indexPerm e).ker.subtype).codRestrict _ (fun x => x.property)

theorem index_kernel [Finite ι] [Group.IsSolvable (Outer S)] (e : M ≃* (ι → S))
    (p : G →* T) (hp : Function.Surjective p) (hm : M ≤ p.ker)
    (hc : Subgroup.centralizer (M : Set G) ≤ p.ker) :
    (indexPerm e).ker ≤ p.ker := by
  let K := (indexPerm e).ker
  rcases ((indexPerm e).normal_ker.map p hp).eq_bot_or_eq_top with hb | ht
  · exact (Subgroup.map_eq_bot_iff _).mp hb
  let q := p.comp K.subtype
  have hq : Function.Surjective q := by
    intro t
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp (show t ∈ K.map p
      from ht.symm ▸ Subgroup.mem_top _)
    exact ⟨⟨g, hg⟩, rfl⟩
  let f := fun i => (outerCoordinate i).comp (fixedMap e)
  have hk : (⨅ i ∈ (Set.univ : Set ι), (f i).ker) ≤ q.ker := by
    intro x hx
    apply kill_inner e p hm hc x.val
    apply inner_of_coordinates (fixedMap e x)
    intro i
    exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx i) (Set.mem_univ _)
  obtain ⟨i, _, hi⟩ := factors_kernel q hq f Set.univ Set.finite_univ hk
  have htop := map_ker_of_solvable q hq (f i)
  exact False.elim (top_ne_bot (htop.symm.trans ((Subgroup.map_eq_bot_iff _).mpr hi)))

end GI.Simple
