module

public import GIReduce.LogSquared.Tables.LocalTrees
public import GITheory.Group.Semisimple.Width

@[expose] public section

/-!
# Recovering the width bound from the original factor images

The action of a full power is needed only for the order argument.
The algorithm itself never enumerates tuples of factor elements.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

structure Copies (T : Type) [Group T] : Prop where
  same : ∀ i, Nonempty (T ≃* (F.original ρ i).range)
  commute : Pairwise fun i j => ∀ x ∈ (F.original ρ i).range, ∀ y ∈ (F.original ρ j).range,
    Commute x y

variable (h : F.Copies ρ T)

include h in
omit [Finite T] in
theorem genuine (ha : ¬ Simple.NaturalAlternating T) : F.Genuine ρ := by
  constructor
  · intro i
    obtain ⟨e⟩ := h.same i
    exact e.symm.isSimpleGroup
  · intro i
    obtain ⟨e⟩ := h.same i
    exact Group.IsPerfect.ofSurjective (show Function.Surjective e.toMonoidHom from e.surjective)
  intro i hi
  obtain ⟨e⟩ := h.same i
  obtain ⟨m,hm,⟨u⟩⟩ := hi
  exact ha ⟨m,hm,⟨e.trans u⟩⟩

include h in
theorem power_width (hn : 0 < n) (ht : (ρ.comap (F.part Finset.univ).subtype).Transitive) :
    2^k ≤ n := by
  let e := fun i => Classical.choice (h.same i)
  let f : Fin k → T →* Equiv.Perm (Fin n) :=
    fun i => (F.original ρ i).range.subtype.comp (e i).toMonoidHom
  have hf : ∀ i, Function.Injective (f i) :=
    fun i => (F.original ρ i).range.subtype_injective.comp (e i).injective
  have hc : Pairwise fun i j => ∀ x y, Commute (f i x) (f j y) :=
    fun i j hij x y => h.commute hij _ (e i x).property _ (e j y).property
  let π := MonoidHom.noncommPiCoprod (N := fun _ => T) f hc
  have hπ : Function.Injective (RightAction.ofPerm π).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact Simple.product_injective (T := fun _ => T) f hf hc
  have hi : F.part Finset.univ ≤ π.range.comap ρ.toPerm := by
    apply (F.part_le _ _).mpr
    intro i _ g hg
    obtain ⟨x,hx⟩ := (e i).surjective ((F.original ρ i).rangeRestrict ⟨g,hg⟩)
    refine ⟨Pi.mulSingle i x,?_⟩
    unfold π
    rw [MonoidHom.noncommPiCoprod_mulSingle]
    exact congrArg Subtype.val hx
  have ht' : (RightAction.ofPerm π).Transitive := by
    intro x y
    obtain ⟨g,hg⟩ := ht x y
    obtain ⟨u,hu⟩ := hi g.property
    refine ⟨u,?_⟩
    change (π u)⁻¹ x = _
    rw [hu,RightAction.inv_toPerm_apply]
    exact hg
  have hn' := (Simple.transitive_product (RightAction.ofPerm π) ht' hπ ⟨0,hn⟩).1
  rwa [Nat.card_fin,Nat.card_fin] at hn'

end Parts
end Flags
end GI.LogSquared.Star
