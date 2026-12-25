module

public import GITheory.Group.Height.Formula
public import GITheory.Group.Height.Powers
public import GITheory.Group.Semisimple.Outer

@[expose] public section

/-!
# Stabilizing an individual simple kernel

The subgroup preserving the kernel acts on the quotient. The index
of the stabilizer counts distinct conjugate kernels. Their simultaneous
quotient is a full direct power, giving an additive length bound.
-/

namespace GI.Height

open Function Subgroup

variable {G T : Type} [Group G] [Group T] {F : Subgroup G} [F.Normal]

def stabilizer (p : F →* T) : Subgroup G where
  carrier := {g | ∀ x, p (MulAut.conjNormal g x) = 1 ↔ p x = 1}
  one_mem' := fun _ => by simp
  mul_mem' {g h} hg hh x := by
    rw [map_mul,MulAut.mul_apply]
    exact (hg _).trans (hh _)
  inv_mem' {g} hg x := by
    have he := (hg (MulAut.conjNormal g⁻¹ x)).symm
    rwa [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply] at he

variable {p : F →* T}

theorem Controls.mem {D : Subgroup G} (hc : ∀ g ∈ D, Controls p g) {g : G} (h : g ∈ D) :
    g ∈ stabilizer p := by
  intro x
  refine ⟨?_,(hc _ h).kernel x⟩
  intro hx
  have he := (hc _ (D.inv_mem h)).kernel _ hx
  rwa [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply] at he

namespace stabilizer

theorem contains (p : F →* T) : F ≤ stabilizer p :=
  fun _ h => Controls.mem (D := F) (fun _ => Controls.of_mem p) h

variable [IsSimpleGroup T] (hp : Surjective p)

include hp

theorem acts (g : stabilizer p) : ∃ e : MulAut T, ∀ x, e (p x) = p (MulAut.conjNormal g.val x) :=
  Simple.equiv_of_kernel_le p hp (p.comp (MulAut.conjNormal g.val).toMonoidHom)
    (hp.comp (MulAut.conjNormal g.val : MulAut F).surjective)
    (fun x hx => (g.property x).mpr hx)

noncomputable def action : stabilizer p →* MulAut T where
  toFun g := Classical.choose (acts hp g)
  map_one' := by
    apply MulEquiv.ext
    intro t
    obtain ⟨x,rfl⟩ := hp t
    rw [Classical.choose_spec (acts hp 1)]
    simp
  map_mul' g h := by
    apply MulEquiv.ext
    intro t
    obtain ⟨x,rfl⟩ := hp t
    rw [Classical.choose_spec (acts hp _),MulAut.mul_apply,
      Classical.choose_spec (acts hp h),Classical.choose_spec (acts hp g)]
    rw [Subgroup.coe_mul,map_mul,MulAut.mul_apply]

theorem action_apply (g : stabilizer p) (x : F) :
    action hp g (p x) = p (MulAut.conjNormal g.val x) :=
  Classical.choose_spec (acts hp g) x

theorem action_inner (g : stabilizer p) :
    action hp g ∈ Simple.inner T ↔
      ∃ t : T, ∀ x : F, p (MulAut.conjNormal g.val x) = t * p x * t⁻¹ := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,fun x => by rw [← action_apply hp,← ht,MulAut.conj_apply]⟩
  rintro ⟨t,ht⟩
  refine ⟨t,MulEquiv.ext ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hp y
  exact (ht x).symm.trans (action_apply hp g x).symm

omit hp [IsSimpleGroup T] in
theorem same_coset (g h : G) :
    (QuotientGroup.mk g : G ⧸ stabilizer p) = QuotientGroup.mk h ↔
    (p.comp (MulAut.conjNormal g⁻¹).toMonoidHom).ker =
      (p.comp (MulAut.conjNormal h⁻¹).toMonoidHom).ker := by
  rw [QuotientGroup.eq]
  constructor
  · intro hm
    ext x
    have he := hm (MulAut.conjNormal h⁻¹ x)
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel_right] at he
    exact he
  intro he x
  have hx := SetLike.ext_iff.mp he (MulAut.conjNormal h x)
  change p (MulAut.conjNormal g⁻¹ (MulAut.conjNormal h x)) = 1 ↔
    p (MulAut.conjNormal h⁻¹ (MulAut.conjNormal h x)) = 1 at hx
  rwa [← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,inv_mul_cancel,map_one,
    MulAut.one_apply] at hx

theorem index [Finite G] [Finite T] [Group.IsPerfect T] :
    Nat.card (G ⧸ stabilizer p) * volume T ≤ volume F := by
  let I := G ⧸ stabilizer p
  let q (i : I) := p.comp (MulAut.conjNormal i.out⁻¹).toMonoidHom
  have hq (i) : Surjective (q i) := hp.comp (MulAut.conjNormal i.out⁻¹ : MulAut F).surjective
  have hd : Injective (fun i => (q i).ker) := by
    intro i j he
    have hs := (same_coset (p := p) i.out j.out).mpr he
    simpa using hs
  let f : F →* (I → T) := MonoidHom.pi q
  have hf : Surjective f := by
    intro t
    obtain ⟨x,hx⟩ := Simple.independent q Set.univ Set.finite_univ
      (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fun i _ => hq i)
      hd.injOn t
    exact ⟨x,funext fun i => hx i (Set.mem_univ _)⟩
  exact (power_bounds T I).1.ge.trans (volume.image f hf)

end stabilizer
end GI.Height

