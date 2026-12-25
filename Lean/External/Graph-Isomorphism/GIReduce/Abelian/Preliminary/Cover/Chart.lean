module

public import GIReduce.Abelian.Preliminary.Cover.Detect
public import GIReduce.Abelian.Heavy.Lists

@[expose] public section

/-!
# Chart data for direct local tests

The full chart top kernel is a permutation cover of each local factor.
Clipping to that coordinate and adjoining the old denominator computes
its kernel by one restriction sift. The heavy test is then applied on
this same domain, without obtaining a representation of the factor.
-/

namespace GI.Abelian.Preliminary.Cover

open GI.Service GI.Faithful Subgroup

structure Chart (H : Type) (Q I : Type*) [Group H] [Group Q] (n : ℕ) where
  view : Domain H (Fin n)
  top : H →* Q
  roots : List H
  generated : listGroup roots = top.ker
  invisible : List H
  clip : (I → Bool) → H → H
  rows : List I
  complete : ∀ i, i ∈ rows

namespace Chart

variable {H : Type} {Q I : Type*} [Group H] [Group Q] {n : ℕ} (C : Chart H Q I n)

def kernel := fullList C.top.ker C.roots C.generated

theorem kernel_generated : listGroup C.kernel = ⊤ :=
  fullList_eq _ _ _

theorem kernel_length : C.kernel.length = C.roots.length :=
  liftList_length _ _ C.generated.le

variable [DecidableEq I]

def denominator (i : I) : List C.top.ker :=
  restriction C.kernel C.invisible (fun x => C.clip (Direct.singleton i) x.val)
    (C.view.restrict C.top.ker).ρ.toPerm C.view.ρ.toPerm

theorem denominator_length (i : I) :
    (C.denominator i).length ≤ C.roots.length + C.invisible.length + (n+(n+n))*((n+n)+n) := by
  apply (restriction_length _ _ _ _ _ (C.view.restrict C.top.ker).faithful C.view.faithful).trans
  rw [kernel_length]

def test [DecidableEq H] (i : I) :=
  Heavy.Compute.lists (C.view.restrict C.top.ker) C.kernel C.kernel_generated (C.denominator i)

variable {G : Type*} [Group G] {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (π : G →* Q) (e : π.ker ≃* (∀ i, K i))

structure Valid : Prop where
  top : C.top = π.comp q
  onto : Function.Surjective q
  denominator : listGroup C.invisible = q.ker
  clip : Clips q π e C.clip

variable {C q π e} (h : C.Valid q π e)

def Valid.entry (i : I) : C.top.ker →* K i :=
  (Pi.evalMonoidHom K i).comp (e.toMonoidHom.comp (Direct.toKernel q π C.top h.top))

theorem Valid.entry_onto (i : I) : Function.Surjective (h.entry i) := by
  intro x
  let t := e.symm (Pi.mulSingle i x)
  obtain ⟨a,ha⟩ := h.onto t.val
  have ht : a ∈ C.top.ker := by
    rw [h.top,MonoidHom.mem_ker,MonoidHom.comp_apply,ha]
    exact t.property
  have he : Direct.toKernel q π C.top h.top ⟨a,ht⟩ = t := Subtype.ext ha
  refine ⟨⟨a,ht⟩,?_⟩
  change e (Direct.toKernel q π C.top h.top ⟨a,ht⟩) i = x
  rw [he,show t = e.symm _ from rfl,e.apply_symm_apply,Pi.mulSingle_eq_same]

def Valid.inclusion (_ : C.Valid q π e) (i : I) : K i →* G :=
  π.ker.subtype.comp (e.symm.toMonoidHom.comp (MonoidHom.mulSingle K i))

theorem Valid.injective (i : I) : Function.Injective (h.inclusion i) := by
  intro x y hxy
  have he : MonoidHom.mulSingle K i x = MonoidHom.mulSingle K i y :=
    e.symm.injective (π.ker.subtype_injective hxy)
  change (Pi.mulSingle i x : ∀ i, K i) = Pi.mulSingle i y at he
  simpa only [Pi.mulSingle_eq_same] using congrFun he i

theorem Valid.clip_entry (i : I) (x : C.top.ker) :
    q (C.clip (Direct.singleton i) x.val) = h.inclusion i (h.entry i x) := by
  rw [Direct.clip_eq q π e C.top h.top C.clip h.clip Direct.singleton i x]
  apply congrArg Subtype.val
  apply e.injective
  change _ = e (e.symm (Pi.mulSingle i (h.entry i x)))
  rw [e.apply_symm_apply]
  ext j
  rw [Direct.mask_apply]
  by_cases he : j = i
  · subst j
    rw [Pi.mulSingle_eq_same,ite_eq_left (show Direct.singleton i i = true by simp [Direct.singleton])]
    rfl
  rw [Pi.mulSingle_eq_of_ne he,ite_eq_right (by simp [Direct.singleton,he])]

theorem Valid.denominator_eq (i : I) : listGroup (C.denominator i) = (h.entry i).ker := by
  let ρ := (h.inclusion i).comp (h.entry i)
  have ht : listGroup (C.denominator i) = listGroup C.kernel ⊓ ρ.ker :=
    restriction_exact _ _ _ q ρ (fun x _ => h.clip_entry i x) h.denominator _ _
      (C.view.restrict C.top.ker).faithful C.view.faithful
  rw [ht,C.kernel_generated,top_inf_eq]
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  change h.inclusion i (h.entry i x) = 1 ↔ h.entry i x = 1
  rw [← map_one (h.inclusion i),(h.injective i).eq_iff]

end Chart

end GI.Abelian.Preliminary.Cover
