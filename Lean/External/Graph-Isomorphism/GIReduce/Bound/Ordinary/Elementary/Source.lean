module

public import GIReduce.Vector.Affine.Descent.Cut

@[expose] public section

/-!
# A module section of the original discrepancy

The new group is a subgroup of the original pair group, on precisely
the same permutation domain. Its module is a subquotient of the original
module on restriction to that subgroup. The map on this section is
retained through both children of every invariant cut.
-/

namespace GI.Vector.Affine.Frame

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M N : Frame.{0,0} p P d}

structure Source (M N : Frame.{0,0} p P d) where
  embed : N.G →* M.G
  faithful : Function.Injective embed
  same : ∀ x g, N.π.act x g = M.π.act x (embed g)
  part : Submodule (ZMod p) M.V
  project : part →ₗ[ZMod p] N.V
  onto : Function.Surjective project
  carry : ∀ (g : N.G) (x : part), ∃ y : part,
    M.action.act (embed g) x.val = y.val ∧ N.action.act g (project x) = project y

namespace Source

def start (M : Frame.{0,0} p P d) : Source M M where
  embed := MonoidHom.id _
  faithful := Function.injective_id
  same _ _ := rfl
  part := ⊤
  project := (⊤ : Submodule (ZMod p) M.V).subtype
  onto x := ⟨⟨x,Submodule.mem_top⟩,rfl⟩
  carry _ _ := ⟨⟨_,Submodule.mem_top⟩,rfl,rfl⟩

variable (A : Source M N) (C : N.Cut)

def upper : Source M C.upper where
  embed := A.embed
  faithful := A.faithful
  same := A.same
  part := A.part
  project := C.U.mkQ.comp A.project
  onto := C.U.mkQ_surjective.comp A.onto
  carry g x := by
    obtain ⟨y,hv,he⟩ := A.carry g x
    exact ⟨y,hv,congrArg C.U.mkQ he⟩

def inside : Submodule (ZMod p) M.V := (C.U.comap A.project).map A.part.subtype

theorem below : A.inside C ≤ A.part := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem stays (x : A.inside C) :
    A.project (Submodule.inclusion (A.below C) x) ∈ C.U := by
  obtain ⟨v,hv,he⟩ := x.property
  have e : Submodule.inclusion (A.below C) x = v := Subtype.ext he.symm
  rw [e]
  exact hv

def restrict : A.inside C →ₗ[ZMod p] C.U :=
  (A.project.comp (Submodule.inclusion (A.below C))).codRestrict C.U (A.stays C)

theorem restrict_onto : Function.Surjective (A.restrict C) := by
  intro x
  obtain ⟨u,h⟩ := A.onto x.val
  have hu : A.project u ∈ C.U := h.symm ▸ x.property
  exact ⟨⟨u.val,u,hu,rfl⟩,Subtype.ext h⟩

def lower (s : List N.G) : Source M (C.lower.restrict s) where
  embed := A.embed.comp (listGroup s).subtype
  faithful := A.faithful.comp (listGroup s).subtype_injective
  same x g := A.same x g.val
  part := A.inside C
  project := A.restrict C
  onto := A.restrict_onto C
  carry g x := by
    obtain ⟨y,hv,he⟩ := A.carry g.val (Submodule.inclusion (A.below C) x)
    have hy : A.project y ∈ C.U := (C.stable g.val).le ⟨_,A.stays C x,he⟩
    exact ⟨⟨y.val,y,hy,rfl⟩,hv,Subtype.ext he⟩

theorem factors (g : N.G) (hg : ∀ x, M.action.act (A.embed g) x = x) :
    ∀ v, N.action.act g v = v := by
  intro v
  obtain ⟨x,rfl⟩ := A.onto v
  obtain ⟨y,hv,he⟩ := A.carry g x
  exact he.trans (congrArg A.project (Subtype.ext (hv.symm.trans (hg _))))

end Source
end GI.Vector.Affine.Frame
