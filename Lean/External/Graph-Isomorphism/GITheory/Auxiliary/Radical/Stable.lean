module

public import GITheory.Auxiliary.Radical.Products

@[expose] public section

/-!
# The translation subspace is a bimodule over the matched residues

The product rule works on the original ideal. If either coefficient
has zero residue, one of the two terms already lies in the next power.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

theorem thin_le (r : L.matched) (hr : r ∈ L.thin) : L.diff r ∈ L.Z :=
  ((show L.thin.map L.diff ≤ L.Z from le_sup_right) ⟨r,hr,rfl⟩)

theorem pre_stable (r : L.matched) : L.Z ≤ L.Z.comap (L.pre r.val.1) := by
  refine sup_le (fun _ h => L.lower_le (L.pre_lower _ h)) ?_
  rintro _ ⟨t,ht,rfl⟩
  have hv : L.proj t = 0 := ht
  have hm : r*t ∈ L.thin := by
    change L.proj (r*t) = 0
    rw [map_mul,hv,mul_zero]
  have h := L.thin_le _ hm
  rw [L.diff_mul] at h
  rw [Submodule.mem_comap]
  simpa only [add_sub_cancel_right] using L.Z.sub_mem h
    (L.post_zero t.val.2 ((L.proj_snd t).symm.trans hv) (L.diff r))

theorem post_stable (t : L.matched) : L.Z ≤ L.Z.comap (L.post t.val.2) := by
  refine sup_le (fun _ h => L.lower_le (L.post_lower _ h)) ?_
  rintro _ ⟨r,hr,rfl⟩
  have hv : L.proj r = 0 := hr
  have hm : r*t ∈ L.thin := by
    change L.proj (r*t) = 0
    rw [map_mul,hv,zero_mul]
  have h := L.thin_le _ hm
  rw [L.diff_mul] at h
  rw [Submodule.mem_comap]
  simpa only [add_sub_cancel_left] using L.Z.sub_mem h (L.pre_zero r.val.1 hv (L.diff t))

def onLeft (r : L.matched) := L.Z.mapQ L.Z (L.pre r.val.1) (L.pre_stable r)
def onRight (r : L.matched) := L.Z.mapQ L.Z (L.post r.val.2) (L.post_stable r)

theorem onLeft_cls (r : L.matched) (x : L.U) :
    L.onLeft r (L.cls x) = L.cls (L.pre r.val.1 x) := rfl

theorem onRight_cls (r : L.matched) (x : L.U) :
    L.onRight r (L.cls x) = L.cls (L.post r.val.2 x) := rfl

theorem repr (x : L.V) : ∃ y, L.cls y = x := Submodule.mkQ_surjective L.Z x

theorem by_rep {a b : End F L.V} (h : ∀ x, a (L.cls x) = b (L.cls x)) : a = b := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := L.repr x
  exact h _

theorem onLeft_eq {r t : L.matched} (he : L.read r = L.read t) : L.onLeft r = L.onLeft t :=
  L.by_rep fun x => L.pre_eq (congrArg Subtype.val he) x

theorem onRight_eq {r t : L.matched} (he : L.read r = L.read t) : L.onRight r = L.onRight t :=
  L.by_rep fun x => L.post_eq
    (((L.proj_snd r).symm.trans (congrArg Subtype.val he)).trans (L.proj_snd t)) x

end Layer

end GI.Auxiliary.Radical
