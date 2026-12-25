module

public import GITheory.Abelian.Preliminary.Direct.Mask
public import GIReduce.Bound.Height.AlignedTables.Numbered

@[expose] public section

/-!
# Moving the heavy rows

Choose common coordinates on the mutually isomorphic kernel groups.
The action on one coordinate and its destination are jointly unique.
Consequently the transport law is coherent even if the top action
has several orbits.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Match

open Subgroup Function

variable {G Q I T : Type} [Group G] [Group Q] [Group T]
    {K : I → Type} [∀ i, Group (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}

structure Common (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (T : Type) [Group T] where
  moves : Moves π e
  coord : ∀ i, K i ≃* T
  large : Nontrivial T

namespace Common

variable (M : Common π e T)

def atRow (i : I) (x : π.ker) : T := M.coord i (e x i)

def Carries (g : G) (i : I) (a : I × MulAut T) : Prop :=
  ∀ x : π.ker, M.atRow a.1 (MulAut.conjNormal g x) = a.2 (M.atRow i x)

theorem exists_carries (g : G) (i : I) : ∃ a, M.Carries g i a := by
  obtain ⟨j,b,hb⟩ := M.moves g⁻¹ i
  refine ⟨⟨j,(M.coord i).symm.trans (b.symm.trans (M.coord j))⟩,?_⟩
  intro x
  have h := hb (MulAut.conjNormal g x)
  rw [map_inv,MulAut.inv_apply_self] at h
  simp only [atRow,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  rw [h,MulEquiv.symm_apply_apply]

theorem rows_onto (i : I) : Surjective (M.atRow i) := by
  classical
  intro t
  refine ⟨e.symm (Pi.mulSingle i ((M.coord i).symm t)),?_⟩
  simp [atRow]

theorem unique {g : G} {i : I} {a b : I × MulAut T}
    (ha : M.Carries g i a) (hb : M.Carries g i b) : a = b := by
  classical
  have hi : a.1 = b.1 := by
    by_contra h
    have := M.large
    obtain ⟨t,ht⟩ := exists_ne (1 : T)
    let y := e.symm (Pi.mulSingle a.1 ((M.coord a.1).symm t))
    let x := (MulAut.conjNormal g)⁻¹ y
    have hh : MulAut.conjNormal g x = y := MulAut.apply_inv_self _ _ _
    have hv := hb x
    rw [hh,show M.atRow b.1 y = 1 from by
      simp [atRow,y,Pi.mulSingle_eq_of_ne (Ne.symm h)]] at hv
    have hz : M.atRow i x = 1 :=
      b.2.injective (hv.symm.trans b.2.map_one.symm)
    have hw := ha x
    rw [hh,hz,map_one,show M.atRow a.1 y = t from by simp [atRow,y]] at hw
    exact ht hw
  refine Prod.ext hi ?_
  ext t
  obtain ⟨x,rfl⟩ := M.rows_onto i t
  rw [← ha x,← hb x,hi]

def move (g : G) (i : I) := (M.exists_carries g i).choose

theorem move_spec (g : G) (i : I) : M.Carries g i (M.move g i) :=
  (M.exists_carries g i).choose_spec

theorem move_one (i : I) : M.move 1 i = (i,1) :=
  M.unique (M.move_spec _ _) (fun _ => by simp)

theorem move_mul (g h : G) (i : I) : M.move (g*h) i =
    ((M.move g (M.move h i).1).1,(M.move g (M.move h i).1).2 * (M.move h i).2) := by
  refine M.unique (M.move_spec _ _) (fun x => ?_)
  rw [map_mul,MulAut.mul_apply,M.move_spec g (M.move h i).1,M.move_spec h i]
  rfl

theorem move_kernel (x : π.ker) (i : I) :
    M.move x.val i = (i,MulAut.conj (M.atRow i x)) := by
  refine M.unique (M.move_spec _ _) (fun y => ?_)
  have he : MulAut.conjNormal x.val y = x*y*x⁻¹ := rfl
  simp only [he,atRow,map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,MulAut.conj_apply]

end Common
end GI.Abelian.Preliminary.Match
