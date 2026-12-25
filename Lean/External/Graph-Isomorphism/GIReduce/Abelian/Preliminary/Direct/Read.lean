module

public import GIReduce.Abelian.Preliminary.Direct.Detect
public import GITheory.Group.Services.Search.Piece

@[expose] public section

/-!
# Reading an individual action on the chart kernel

The same clipping operation used for assembled generators reads each
component action. Thus the class detector needs only the joint action
map and the top map on the chart.
-/

namespace GI.Abelian.Preliminary.Direct

open GI.Faithful GI.Service Subgroup

variable {H G Q I P : Type*} [Group H] [Group G] [Group Q] [Group P]
    {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (π : G →* Q) (e : π.ker ≃* (∀ i, K i))
    (θ : H →* Q) (hθ : θ = π.comp q)

def toKernel : θ.ker →* π.ker :=
  (q.comp θ.ker.subtype).codRestrict π.ker (fun x => by
    change π (q x.val) = 1
    rw [← MonoidHom.comp_apply,← hθ]
    exact x.property)

def kernelInput (r : Request H) (L : Lifts θ r.left) :=
  liftList θ.ker L.kernel (L.kernel_eq.le.trans inf_le_right)

theorem kernelInput_image (r : Request H) (L : Lifts θ r.left) :
    (listGroup (kernelInput θ r L)).map (toKernel q π θ hθ) = source π (r.left.map q) := by
  apply map_injective π.ker.subtype_injective
  rw [map_map]
  have he : π.ker.subtype.comp (toKernel q π θ hθ) = q.comp θ.ker.subtype := rfl
  rw [he,← map_map,← listGroup_map,kernelInput,liftList_map,← listGroup_map,
    kernel_onto q π r θ L hθ,source,map_comap_eq,subtype_range,inf_comm]

variable (clip : (I → Bool) → H → H) (hc : Clips q π e clip)

include hc in
theorem clip_eq (b : I → I → Bool) (i : I) (x : θ.ker) :
    q (clip (b i) x.val) = (mask π e b i (toKernel q π θ hθ x)).val := by
  obtain ⟨y,hy,he⟩ := hc (b i) x.val (toKernel q π θ hθ x).property
  exact hy.symm.trans (congrArg Subtype.val (e.injective (funext fun j =>
    (he j).trans (mask_apply π e b i j _).symm)))

variable [DecidableEq I] (E : ∀ i, Subgroup (K i)) [(product π e E).Normal]
    (f : H →* P) (hf : Presents q f (joint π e E))

def singleton (i j : I) := decide (j = i)

def read (i : I) : θ.ker →* P where
  toFun x := f (clip (singleton i) x.val)
  map_one' := by
    refine Eq.trans ?_ (map_one f)
    apply (hf _ 1).mpr
    rw [clip_eq q π e θ hθ clip hc singleton i,map_one,map_one,coe_one,map_one q]
  map_mul' x y := by
    rw [← map_mul f]
    apply (hf _ _).mpr
    rw [clip_eq q π e θ hθ clip hc singleton i,map_mul q,
      clip_eq q π e θ hθ clip hc singleton i,clip_eq q π e θ hθ clip hc singleton i,
      map_mul,map_mul,coe_mul]

theorem reads : Reads (read q π e θ hθ clip hc E f hf) π e E (toKernel q π θ hθ) := by
  intro i x
  change f (clip (singleton i) x.val) = 1 ↔ _
  have eq : f (clip (singleton i) x.val) = 1 ↔
      joint π e E (q (clip (singleton i) x.val)) = 1 := by
    simpa only [map_one] using hf (clip (singleton i) x.val) 1
  rw [eq,clip_eq q π e θ hθ clip hc singleton i,joint_iff]
  constructor
  · intro h
    simpa only [mask_apply,singleton,decide_eq_true_eq,ite_true] using h i
  intro hi j
  simp only [mask_apply,singleton,decide_eq_true_eq]
  split
  · subst j
    exact hi
  exact one_mem _

end GI.Abelian.Preliminary.Direct
