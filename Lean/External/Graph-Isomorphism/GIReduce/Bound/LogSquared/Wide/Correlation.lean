module

public import GIReduce.Bound.LogSquared.Wide.Support

@[expose] public section

/-!
# Changing the ambient cover of a coset

Keep the old coordinate while adjoining every lift of its new image.
The relation between the two coordinates is an equality downstairs.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Change
open GI.Faithful
variable {G Y Z L : Type} [Group G] [Group Y] [Group Z] [Group L]
    (θ : G →* Y) (π : Y →* Z) (ks : List Y) (hk : listGroup ks = π.ker)
    (a b : GeneratorCoset G)

def close (x : GeneratorCoset Y) : GeneratorCoset Y :=
  ⟨x.generators ++ ks, x.rep⟩

include hk in
theorem close_set (x : GeneratorCoset Y) :
    (close ks x).solutions = π ⁻¹' (π '' x.solutions) := by
  rw [close,GeneratorCoset.solutions,GeneratorCoset.solutions,
    listGroup_append,hk,project_coset,lift_coset,Subgroup.comap_map_eq]

def paired : GeneratorCoset (G × Y) :=
  close (productGenerators [] ks) (a.project ((MonoidHom.id G).prod θ))

include hk in
theorem paired_set (x : G × Y) :
    x ∈ (paired θ ks a).solutions ↔ x.1 ∈ a.solutions ∧ π x.2 = π (θ x.1) := by
  let f := (MonoidHom.id G).prodMap π
  have hr : listGroup (productGenerators ([] : List G) ks) = f.ker := by
    rw [listGroup_product,hk,show listGroup ([] : List G) = ⊥ by simp [listGroup]]
    ext y
    rw [Subgroup.mem_prod,Subgroup.mem_bot,MonoidHom.mem_ker,MonoidHom.mem_ker]
    exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
  rw [paired,close_set f _ hr,GeneratorCoset.project_correct,Set.mem_preimage,
    Set.image_image]
  constructor
  · rintro ⟨g,hg,he⟩
    have he₁ : g = x.1 := congrArg Prod.fst he
    have he₂ : π (θ g) = π x.2 := congrArg Prod.snd he
    subst g
    exact ⟨hg,he₂.symm⟩
  exact fun h => ⟨x.1,h.1,Prod.ext rfl h.2.symm⟩

def send := close ks (a.project θ)

include hk in
theorem second : (MonoidHom.snd G Y) '' (paired θ ks a).solutions = (send θ ks a).solutions := by
  rw [send,close_set π _ hk,GeneratorCoset.project_correct,Set.image_image]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hg,he⟩ := (paired_set θ π ks hk a x).mp hx
    exact ⟨x.1,hg,he.symm⟩
  rintro ⟨g,hg,he⟩
  exact ⟨(g,y),(paired_set θ π ks hk a _).mpr ⟨hg,he.symm⟩,rfl⟩

end GI.LogSquared.Wide.Change
