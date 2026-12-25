module

public import GIReduce.Bound.Height.Factors.Lift

@[expose] public section

/-!
# Finding the transported factor number

An isomorphism of permutation covers respecting the denominators
takes a simple kernel to exactly one kernel in the other enumeration.
Checking one inclusion on generators suffices by simplicity.
-/

namespace GI.Height.Compute

open Service Function Subgroup

variable {G H G' H' X : Type} [Group G] [Group H] [Group G'] [Group H']
    {π : G →* H} {π' : G' →* H'} {n m : ℕ}

structure Carry (π : G →* H) (π' : G' →* H') where
  map : G ≃* G'
  respects : ∀ g, π' (map g) = 1 ↔ π g = 1

def Carry.symm (a : Carry π π') : Carry π' π where
  map := a.map.symm
  respects g := (a.respects (a.map.symm g)).symm.trans (by rw [a.map.apply_symm_apply])

namespace Enumeration

variable (e : Enumeration π n) (f : Enumeration π' m) (a : Carry π π')
    (i : e.Index) (j : f.Index)

def Relates := ∀ g, e.p i g = 1 ↔ f.p j (a.map g) = 1

theorem relates_iff :
    e.Relates f a i j ↔ (e.p i).ker ≤ ((f.p j).comp a.map.toMonoidHom).ker := by
  rw [Simple.kernel_le_iff_eq _ (e.onto i) _ ((f.onto j).comp a.map.surjective)]
  exact ⟨fun h => Subgroup.ext h,fun h g => SetLike.ext_iff.mp h g⟩

theorem Relates.symm (h : e.Relates f a i j) : f.Relates e a.symm j i := by
  intro g
  exact (show f.p j g = 1 ↔ f.p j (a.map (a.map.symm g)) = 1 by
    rw [a.map.apply_symm_apply]).trans (h _).symm

theorem Relates.unique {j k : f.Index} (h : e.Relates f a i j) (h' : e.Relates f a i k) :
    j = k := by
  apply f.injective
  ext y
  obtain ⟨g,rfl⟩ := a.map.surjective y
  exact (h g).symm.trans (h' g)

theorem related : ∃ j, e.Relates f a i j := by
  let q := (e.p i).comp a.map.symm.toMonoidHom
  have hk : π'.ker ≤ q.ker := fun g hg =>
    e.covers i ((a.symm.respects g).mpr hg)
  obtain ⟨j,φ,hφ⟩ := f.find q ((e.onto i).comp a.map.symm.surjective) hk
  refine ⟨j,?_⟩
  intro g
  have he : φ (f.p j (a.map g)) = e.p i g :=
    (hφ _).trans (congrArg (e.p i) (a.map.symm_apply_apply g))
  rw [← he,map_eq_one_iff φ φ.injective]

variable [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

def fits :=
  ((e.item i).kernel D s).all fun g => decide (f.p j (a.map g) = 1)

include hs in
theorem fits_iff : e.fits f a i j D s ↔ e.Relates f a i j := by
  rw [fits,List.all_eq_true,e.relates_iff,← (e.item i).kernel_eq D s hs,listGroup,closure_le]
  simp only [decide_eq_true_eq]
  rfl

def moved : {j : f.Index // e.Relates f a i j} :=
  let l := List.finRange f.maps.length
  have h : ∃ j ∈ l, e.fits f a i j D s = true := by
    obtain ⟨u,hu⟩ := e.related f a i
    exact ⟨u,List.mem_finRange _,(e.fits_iff _ _ _ _ _ _ hs).mpr hu⟩
  let u := pick l _ h
  ⟨u.val,(e.fits_iff _ _ _ _ _ _ hs).mp u.property.2⟩

end Enumeration
end GI.Height.Compute

