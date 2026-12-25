module

public import GITheory.Group.Height.Outer.Opposite.Height

@[expose] public section

/-!
# One local normalizer suffices when the pair can be exchanged

Conjugating the pair stabilizer by an exchange element gives a second
projection into the first local normalizer. These two maps still
separate points. The Sylow orbit condition supplies an exchange element.
-/

namespace GI.Height.OuterBudget.Opposite

open GI.Simple Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] {U V : Subgroup G} {w : G}
    (hu : turn U w = V) (hv : turn V w = U)

include hu hv in
theorem switched (a : pair U V) :
    MulAut.conj (MulAut.conj w) a.val ∈ pair U V := by
  let s := MulAut.conj w
  have e : s • U = V := hu
  have f : s • V = U := hv
  have l : a.val • U = U := a.property.1
  have r : a.val • V = V := a.property.2
  change (s * a.val * s⁻¹) • U = U ∧ (s * a.val * s⁻¹) • V = V
  rw [mul_smul,mul_smul,mul_smul,mul_smul,inv_smul_eq_iff.mpr f.symm,
    inv_smul_eq_iff.mpr e.symm,r,l,e,f]
  exact ⟨rfl,rfl⟩

def switch : pair U V →* pair U V :=
  ((MulAut.conj (MulAut.conj w)).toMonoidHom.comp (pair U V).subtype).codRestrict _
    (switched hu hv)

def twin : pair U V →* localNormalizer U V × localNormalizer U V :=
  (projection U V).prod ((projection U V).comp (switch hu hv))

theorem twin_injective (gen : U ⊔ V = ⊤) : Function.Injective (twin hu hv) := by
  intro a b he
  let N := localNormalizer U V
  let L := a.val.toMonoidHom.eqLocus b.val.toMonoidHom
  have hU : U ≤ L := fun x hx => congrArg
    (fun e : N × N => (e.1.val ⟨x,hx⟩).val) he
  have hV : V ≤ L := by
    intro x hx
    let s := MulAut.conj w
    have hm : s x ∈ U := hv ▸ (show s x ∈ turn V w from ⟨x,hx,rfl⟩)
    have h := congrArg (fun e : N × N => (e.2.val ⟨s x,hm⟩).val) he
    change (s * a.val * s⁻¹) (s x) = (s * b.val * s⁻¹) (s x) at h
    simp only [MulAut.mul_apply,MulAut.inv_apply,MulEquiv.symm_apply_apply] at h
    exact s.injective h
  have hl : L = ⊤ := top_unique (gen ▸ sup_le hU hV)
  exact Subtype.ext (MulEquiv.ext fun x => show x ∈ L from hl.symm ▸ mem_top x)

theorem swap_of_orbit {p : ℕ} [Fact p.Prime] [Finite G] (P Q : Sylow p G)
    (dis : Disjoint P.toSubgroup Q.toSubgroup)
    (orbit : ∀ R : Sylow p G, Disjoint P.toSubgroup R.toSubgroup →
      ∃ u ∈ P.toSubgroup, R.toSubgroup = turn Q.toSubgroup u) :
    ∃ w : G, turn P.toSubgroup w = Q.toSubgroup ∧ turn Q.toSubgroup w = P.toSubgroup := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G P Q
  have h : Disjoint (g⁻¹ • Q).toSubgroup (g⁻¹ • P).toSubgroup :=
    Subgroup.disjoint_map (MulAut.conj g⁻¹).injective dis.symm
  rw [← hg,inv_smul_smul] at h
  obtain ⟨u,hu,he⟩ := orbit (g⁻¹ • P) h
  refine ⟨g*u,?_,?_⟩
  · have hf : turn P.toSubgroup u = P.toSubgroup :=
      mem_normalizer_iff_map_conj_eq.mp (P.toSubgroup.le_normalizer hu)
    rw [turn_mul,hf]
    exact congrArg Sylow.toSubgroup hg
  · rw [turn_mul,← he]
    exact congrArg Sylow.toSubgroup (smul_inv_smul g P)

theorem derived_of_swap {i : ℕ} (gen : U ⊔ V = ⊤)
    (norm : ∀ a : MulAut G, ∃ t : G, MulAut.conj t * a ∈ pair U V)
    (swap : ∃ w : G, turn U w = V ∧ turn V w = U)
    (left : Subgroup.derivedSeries (localNormalizer U V) i = ⊥) :
    Subgroup.derivedSeries (Outer G) i = ⊥ := by
  obtain ⟨w,hu,hv⟩ := swap
  apply derived norm
  apply bot_unique
  intro a ha
  apply mem_bot.mpr
  apply twin_injective hu hv gen
  rw [map_one]
  exact Prod.ext (trivial_image (projection U V) left le_rfl ha)
    (trivial_image ((projection U V).comp (switch hu hv)) left le_rfl ha)

theorem fits_of_swap {S : Type} [Group S] [Finite S] {A B : Subgroup S} {i : ℕ}
    (gen : A ⊔ B = ⊤) (norm : ∀ a : MulAut S, ∃ t : S, MulAut.conj t * a ∈ pair A B)
    (swap : ∃ w : S, turn A w = B ∧ turn B w = A)
    (left : ∀ X : Subgroup (localNormalizer A B), At i X) : Fits S i := by
  obtain ⟨w,hu,hv⟩ := swap
  intro L
  let F := project A B
  let D := L.comap F
  have hd := at_of_coordinates ((twin hu hv).comp D.subtype)
    ((twin_injective hu hv gen).comp D.subtype_injective) left left
  rw [max_self] at hd
  exact hd.image (F.subgroupComap L) (F.subgroupComap_surjective L (project_onto norm))

end GI.Height.OuterBudget.Opposite
