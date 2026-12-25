module

public import GITheory.Group.Height.Proper.Supplement
public import GITheory.Group.Height.FactorAction

@[expose] public section

/-!
# Homogeneous rows of simple factors

Coordinates are projections of a normal subgroup. Surjectivity, independence
and joint faithfulness identify this subgroup with the entire direct power.
The transport condition expresses transitivity on kernels, so an ordering
of the factors or a preferred choice of isomorphisms is unnecessary.
-/

namespace GI.Height.Proper

open Function Subgroup

variable {P I T : Type} [Group P] [Group T] {F A : Subgroup P} [F.Normal]

structure Row (p : I → F →* T) : Prop where
  onto : ∀ i, Surjective (p i)
  separate : ∀ x, (∀ i, p i x = 1) → x = 1
  distinct : Injective (fun i => (p i).ker)
  transitive : ∀ i j, ∃ g : P, ∀ x : F, p j (MulAut.conjNormal g x) = 1 ↔ p i x = 1

namespace Row

variable {p : I → F →* T} (r : Row p)

include r

theorem supplement (h : A ⊔ F = ⊤) (i j : I) :
    ∃ a : A, ∀ x : F, p j (MulAut.conjNormal a.val x) = 1 ↔ p i x = 1 := by
  obtain ⟨g,hg⟩ := r.transitive i j
  obtain ⟨b,hb,a,ha,rfl⟩ := mem_sup_of_normal_left.mp
    (show g ∈ F ⊔ A from (sup_comm A F ▸ h : F ⊔ A = ⊤).symm ▸ mem_top g)
  refine ⟨⟨a,ha⟩,fun x => ?_⟩
  have ht := hg x
  rw [map_mul,MulAut.mul_apply,stabilizer.contains (p j) hb] at ht
  exact ht

theorem separate_restricted (A : Subgroup P) (x : F.subgroupOf A)
    (hx : ∀ i, coord A (p i) x = 1) : x = 1 := by
  exact Subtype.ext (Subtype.ext (congrArg (fun z : F => z.val)
    (r.separate (⟨x.val.val,x.property⟩ : F) hx)))

variable [Finite I] [IsSimpleGroup T] [Group.IsPerfect T]

noncomputable def equiv : F ≃* (I → T) :=
  MulEquiv.ofBijective (MonoidHom.pi p) (by
    constructor
    · apply (MonoidHom.ker_eq_bot_iff _).mp
      apply bot_unique
      intro x hx
      exact mem_bot.mpr (r.separate x (fun i => congrFun (MonoidHom.mem_ker.mp hx) i))
    intro t
    obtain ⟨x,hx⟩ := Simple.independent p Set.univ Set.finite_univ
      (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fun i _ => r.onto i)
      r.distinct.injOn t
    exact ⟨x,funext (fun i => hx i (Set.mem_univ _))⟩)

theorem equiv_apply (x : F) (i : I) : r.equiv x i = p i x := rfl

theorem transport (g : P) (i : I) (x : F) :
    p (Simple.indexPerm r.equiv g i) (MulAut.conjNormal g x) = 1 ↔ p i x = 1 := by
  let e := Simple.conjugation r.equiv g
  have hm := Simple.moves_factorPerm e i
  have h (y : I → T) : e y (Simple.factorPerm e i) = 1 ↔ y i = 1 := by
    refine ⟨fun hy => ?_,hm.at_one y⟩
    simpa using hm.symm.at_one (e y) hy
  have he : e (r.equiv x) = r.equiv (MulAut.conjNormal g x) := by
    rw [show e = _ from rfl,Simple.conjugation_apply,r.equiv.symm_apply_apply]
  have ht := h (r.equiv x)
  rw [he] at ht
  exact ht

theorem position (g : P) (i j : I) :
    Simple.indexPerm r.equiv g i = j ↔
      ∀ x : F, p j (MulAut.conjNormal g x) = 1 ↔ p i x = 1 := by
  refine ⟨fun h => h ▸ r.transport g i,fun h => ?_⟩
  apply r.distinct
  ext y
  obtain ⟨x,rfl⟩ := (MulAut.conjNormal g : MulAut F).surjective y
  exact (r.transport g i x).trans (h x).symm

end Row
end GI.Height.Proper
