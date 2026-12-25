module

public import GITheory.Algebra.Finite.Solvable.Primitive

@[expose] public section

/-!
# Class-two layers on a permutation cover

The map to the linear image need not be injective. We take centralizers
in that image and pull them back, and record the exact center within the
current layer. This forces the kernel inside the layer to lie in the
scalar subgroup without first computing the global linear kernel.
-/

namespace GI.FiniteAlgebra.Solvable

open Subgroup

variable {G H : Type*} [Group G] [Group H] (f : G →* H)

def commuteWith (E : Subgroup G) : Subgroup G :=
  (centralizer (E.map f : Set H)).comap f

theorem commuteWith_iff (E : Subgroup G) (x : G) :
    x ∈ commuteWith f E ↔ ∀ y ∈ E, f y * f x = f x * f y := by
  rw [commuteWith,Subgroup.mem_comap,mem_centralizer_iff]
  refine ⟨fun h y hy => h _ ⟨y,hy,rfl⟩,?_⟩
  rintro h _ ⟨y,hy,rfl⟩
  exact h y hy

theorem commuteWith_normal (hf : Function.Surjective f) (E : Subgroup G) [E.Normal] :
    (commuteWith f E).Normal := by
  have := (inferInstance : E.Normal).map f hf
  exact (inferInstance : (centralizer (E.map f : Set H)).Normal).comap f

variable {f} {A E D : Subgroup G}

theorem commuteWith_le (h : A ≤ E) : commuteWith f E ≤ commuteWith f A :=
  Subgroup.comap_mono (centralizer_le (Subgroup.map_mono h))

theorem commuteWith_flip (h : A ≤ commuteWith f E) : E ≤ commuteWith f A :=
  fun x hx => (commuteWith_iff f A x).mpr (fun y hy => ((commuteWith_iff f E y).mp (h hy) x hx).symm)

theorem commuteWith_image (h : A ≤ commuteWith f E) :
    A.map f ≤ centralizer (E.map f : Set H) := Subgroup.map_le_iff_le_comap.mpr h

theorem commuteWith_sup (h : A ≤ commuteWith f E) (h' : A ≤ commuteWith f D) :
    A ≤ commuteWith f (E ⊔ D) :=
  commuteWith_flip (sup_le (commuteWith_flip h) (commuteWith_flip h'))

structure Layer (f : G →* H) (A E : Subgroup G) : Prop where
  le : A ≤ E
  central : A ≤ commuteWith f E
  bracket : ⁅E.map f,E.map f⁆ ≤ A.map f
  exact : E ⊓ commuteWith f E ≤ A

namespace Layer

theorem start (h : A ≤ commuteWith f A) : Layer f A A :=
  ⟨le_rfl,h,by rw [commutator_eq_bot_iff_le_centralizer.mpr (commuteWith_image h)]
               exact bot_le,inf_le_left⟩

variable (L : Layer f A E)
include L

theorem abelian : A ≤ commuteWith f A := L.central.trans (commuteWith_le L.le)

theorem reflects {x : G} (hx : x ∈ E) (h : f x ∈ A.map f) : x ∈ A :=
  L.exact ⟨hx,commuteWith_image L.central h⟩

theorem relIndex : (A.map f).relIndex (E.map f) = A.relIndex E := by
  rw [← Subgroup.relIndex_comap,← inf_relIndex_right]
  have he : (A.map f).comap f ⊓ E = A := le_antisymm (fun _ h => L.reflects h.2 h.1)
    (le_inf (Subgroup.le_comap_map _ _) L.le)
  rw [he]

theorem center_image : E.map f ⊓ centralizer (E.map f : Set H) ≤ A.map f := by
  rintro _ ⟨⟨x,hx,rfl⟩,hc⟩
  exact ⟨x,L.exact ⟨hx,hc⟩,rfl⟩

theorem center_eq : center (E.map f) = (A.map f).subgroupOf (E.map f) := by
  ext x
  rw [mem_center_iff,mem_subgroupOf]
  refine ⟨fun h => L.center_image ⟨x.property,mem_centralizer_iff.mpr ?_⟩,?_⟩
  · exact fun y hy => congrArg Subtype.val (h ⟨y,hy⟩)
  · exact fun h y => Subtype.ext (mem_centralizer_iff.mp (commuteWith_image L.central h) _ y.property)

theorem image_chief [A.Normal] [E.Normal] [(A.map f).Normal] [(E.map f).Normal]
    (h : ChiefStep A E) : ChiefStep (A.map f) (E.map f) := by
  refine ⟨lt_of_le_not_ge (Subgroup.map_mono L.le) (fun he => h.strict.not_ge
    (fun _ hx => L.reflects hx (he (Subgroup.mem_map_of_mem f hx)))),?_⟩
  intro N hn ha he
  have h₁ : A ≤ E ⊓ N.comap f := le_inf L.le (Subgroup.map_le_iff_le_comap.mp ha)
  have h₂ : (E ⊓ N.comap f).map f = N := by
    refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr inf_le_right) ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := he hx
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  rcases h.gap _ inferInstance h₁ inf_le_left with h₃ | h₃
  · exact Or.inl (h₂.symm.trans (congrArg (Subgroup.map f) h₃))
  · exact Or.inr (h₂.symm.trans (congrArg (Subgroup.map f) h₃))

end Layer
end GI.FiniteAlgebra.Solvable
