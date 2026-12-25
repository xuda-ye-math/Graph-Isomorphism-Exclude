module

public import GIReduce.LogSquared.Coordinates.AtlasProjection
public import GITheory.Bound.Intersection.Pullback

@[expose] public section

/-!
# Generating the entire kernel by individual local rows
-/

namespace GI.LogSquared.Coordinates


noncomputable section
open GI.Position.Batches.Mixed GI.Vector.Coordinates Equiv
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    (A : Layout G X ι) (w : ι → ℕ) (u p : ℕ)

namespace Atlas
variable {A w u p} (D : Atlas A w u p)

def atColor (i : ι) : List (D.lifted.locals i) :=
  (D.chart i).elements.rows.map (D.encode i)

theorem color_full (i : ι) (g : D.lifted.locals i) : g ∈ D.atColor i := by
  obtain ⟨a,rfl⟩ := (D.encode i).surjective g
  exact List.mem_map_of_mem ((D.chart i).elements.all a)

variable [DecidableEq X] [DecidableEq G]

def atPosition (x : X) :=
  ((D.atColor (A.color x)).filter fun g => decide (D.read (A.color x) g.val = 1)).map
    (D.lifted.single x)

def kernel := D.positionOrder.positions.flatMap D.atPosition

omit [DecidableEq G] in
theorem single_kernel (x : X) (g : D.lifted.locals (A.color x))
    (hg : D.read (A.color x) g.val = 1) :
    D.lifted.single x g ∈ D.projection.ker := by
  apply MonoidHom.mem_ker.mpr
  refine Subtype.ext (Wreath.ext (funext fun y => ?_) rfl)
  change D.read (A.color y) (Pi.mulSingle (M := fun _ => D.Base) x g.val y) = 1
  by_cases e : y = x
  · subst y
    rwa [Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne e,map_one]

theorem kernel_exact : listGroup D.kernel = D.projection.ker := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro a ha
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp ha
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact D.single_kernel x g (of_decide_eq_true (List.mem_filter.mp hg).2)
  intro g hg
  have he := MonoidHom.mem_ker.mp hg
  have hp : g.val.outer = 1 := congrArg (fun a : A.ambient => a.val.outer) he
  apply (Subgroup.mem_map_iff_mem D.lifted.ambient.subtype_injective).mp
  change g.val ∈ (listGroup D.kernel).map D.lifted.ambient.subtype
  rw [Wreath.factor g.val,hp,map_one,mul_one]
  change g.val.base ∈ ((listGroup D.kernel).map D.lifted.ambient.subtype).comap
    (Wreath.baseMap D.Base X)
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro x
  let a : D.lifted.locals (A.color x) := ⟨_,D.lifted.local_mem g x⟩
  have h : D.read (A.color x) a.val = 1 := congrArg (fun y : A.ambient => y.val.base x) he
  have hm : D.lifted.single x a ∈ D.kernel :=
    List.mem_flatMap.mpr ⟨x,D.positionOrder.complete x,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨D.color_full _ _,decide_eq_true h⟩)⟩
  exact ⟨D.lifted.single x a,Subgroup.subset_closure hm,rfl⟩

theorem kernel_length {r : ℕ} (h : LinearLayout A w u r p) :
    D.kernel.length ≤ u * 2^(r^2) := by
  have hx : D.positionOrder.positions.length ≤ u := by
    rw [D.positionOrder.card]
    exact h.slots
  apply le_trans _ (Nat.mul_le_mul_right _ hx)
  apply Query.flatMap_length_le
  intro x _
  erw [atPosition,List.length_map]
  apply (List.length_filter_le _ _).trans
  erw [atColor,List.length_map]
  exact (D.chart (A.color x)).sizes.1.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (h.bounded x) _))

end Atlas
end
end GI.LogSquared.Coordinates
