module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Cut
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Width

@[expose] public section

/-!
# The actual denominator of a preliminary child

The compressed relation list lives in the permutation cover. It contains
all invisible elements. The projected list is a product of row subgroups,
so testing membership on every clipped coordinate detects the complete
kernel of the new presentation.
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

open GI.Service GI.Faithful Subgroup

variable {H G Q I : Type} [Group H] [Group G] [Group Q] {n : ℕ} {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} {N : List H} (h : C.Cut q π e N)

include h

theorem pulled_normal : (listGroup N).Normal := by
  rw [h.full]
  let _ := h.normal
  infer_instance

theorem in_top : listGroup N ≤ C.top.ker := by
  obtain ⟨E,hE⟩ := h.rows
  rw [h.full,hE,h.top,← MonoidHom.comap_ker]
  exact comap_mono (product_le π e E)

theorem contains : q.ker ≤ listGroup N := by
  rw [h.full]
  exact fun g hg => show q g ∈ (listGroup N).map q by
    rw [MonoidHom.mem_ker.mp hg]
    exact one_mem _

variable {P : Type} [Group P] (f : H →* P) (hf : f.ker = listGroup N)

include hf

theorem follows {x y : H} (he : q x = q y) : f x = f y := by
  rw [quotient_agree,hf]
  exact h.contains ((quotient_agree _ _ _).mp he)

theorem classBound {d : ℕ} (onto : Function.Surjective f) (hg : GammaHat d G) :
    GammaHat d P := by
  let hf' : q.ker ≤ f.ker := hf.symm ▸ h.contains
  let lift := QuotientGroup.lift q.ker f hf'
  let M := QuotientGroup.quotientKerEquivOfSurjective q h.onto
  exact GammaHat.of_surjective lift
    (QuotientGroup.lift_surjective_of_surjective _ _ onto hf')
    (GammaHat.of_injective M.toMonoidHom M.injective hg)

variable [DecidableEq I] {E : ∀ i, Subgroup (K i)}
    (he : (listGroup N).map q = product π e E)

include he

omit [DecidableEq I] in
theorem zero_iff (x : C.top.ker) :
    f x.val = 1 ↔ ∀ i, h.toValid.entry i x ∈ E i := by
  rw [← MonoidHom.mem_ker,hf,h.full,Subgroup.mem_comap,he]
  exact product_iff π e E (Direct.toKernel q π C.top h.top x)

theorem row_zero_iff (i : I) (x : C.top.ker) :
    f (C.clip (Direct.singleton i) x.val) = 1 ↔ h.toValid.entry i x ∈ E i := by
  rw [← MonoidHom.mem_ker,hf,h.full,Subgroup.mem_comap,he,
    Direct.clip_eq q π e C.top h.top C.clip h.clip Direct.singleton i x,product_iff]
  constructor
  · intro hz
    have hh := hz i
    rw [Direct.mask_apply,ite_eq_left (by simp [Direct.singleton])] at hh
    exact hh
  intro hi j
  rw [Direct.mask_apply]
  split
  next hh =>
    have : j = i := of_decide_eq_true hh
    subst j
    exact hi
  exact one_mem _

end GI.Abelian.Preliminary.Cover.Chart.Cut
