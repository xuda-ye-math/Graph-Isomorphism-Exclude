module

public import GITheory.Group.Height.Proper.Row

@[expose] public section

/-!
# Diagonal collisions in a proper supplement

Full projections of the intersection need not be independent. In a proper
supplement at least two share a kernel. Transitivity of the supplement on
positions carries this equality to every position, so no kernel occurs
just once.
-/

namespace GI.Height.Proper.Row

open Function Subgroup

variable {P I T : Type} [Group P] [Group T] [Finite I]
    [IsSimpleGroup T] [Group.IsPerfect T] {A F : Subgroup P} [F.Normal]
    {p : I → F →* T} (r : Row p)

include r

theorem collision (h : A ⊔ F = ⊤) (ha : A ≠ ⊤)
    (hf : ∀ i, Surjective (coord A (p i))) :
    ∃ i j, i ≠ j ∧ (coord A (p i)).ker = (coord A (p j)).ker := by
  by_contra! hh
  let q := fun i => coord A (p i)
  have hd : Injective (fun i => (q i).ker) := by
    intro i j he
    exact by_contra fun hn => hh i j hn he
  have hs : F ≤ A := by
    intro x hx
    let y : F := ⟨x,hx⟩
    obtain ⟨w,hw⟩ := Simple.independent q Set.univ Set.finite_univ
      (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fun i _ => hf i)
      hd.injOn (r.equiv y)
    let z : F := ⟨w.val.val,w.property⟩
    have he : z = y := r.equiv.injective (funext (fun i => hw i (Set.mem_univ _)))
    exact (show y.val ∈ A by rw [← he]; exact w.val.property)
  exact ha ((sup_eq_left.mpr hs).symm.trans h)

theorem restricted_transport (a : A) (i : I) (x : F.subgroupOf A) :
    coord A (p (Simple.indexPerm r.equiv a.val i)) (MulAut.conjNormal a x) = 1 ↔
      coord A (p i) x = 1 := by
  unfold coord
  rw [MonoidHom.comp_apply,restrict_commute,MonoidHom.comp_apply]
  exact r.transport _ _ _

theorem repeat_kernel (h : A ⊔ F = ⊤) (ha : A ≠ ⊤)
    (hf : ∀ i, Surjective (coord A (p i))) (k : I) :
    ∃ l, k ≠ l ∧ (coord A (p k)).ker = (coord A (p l)).ker := by
  obtain ⟨i,j,hij,he⟩ := r.collision h ha hf
  obtain ⟨a,ha'⟩ := r.supplement h i k
  have hk := (r.position _ _ _).mpr ha'
  refine ⟨Simple.indexPerm r.equiv a.val j,?_,?_⟩
  · rw [← hk]
    exact (Simple.indexPerm r.equiv a.val).injective.ne hij
  rw [← hk]
  ext x
  obtain ⟨y,rfl⟩ := (MulAut.conjNormal a : MulAut (F.subgroupOf A)).surjective x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,r.restricted_transport,r.restricted_transport]
  exact SetLike.ext_iff.mp he y

end GI.Height.Proper.Row
