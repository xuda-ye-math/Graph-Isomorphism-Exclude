module

public import GIReduce.Algebra.Finite.Selection.Inspect
public import GITheory.Algebra.Finite.Solvable.Charges
public import GIReduce.Algebra.Finite.Transport.End
public import GIReduce.Position.Batches.SubgroupScan

@[expose] public section

/-!
# Testing centralization in the image

The group used by the algorithm stays on the faithful permutation
cover. For the centralizer of a subgroup in the linear image it suffices
to compare products of operators on a list of generators. The small-index
Schreier procedure recovers generators of the full preimage.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Module Solvable GI.Linear GI.Position.Batches Subgroup

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] (N : Frame p P)

abbrev imageMap := N.action.left.rangeRestrict
abbrev central := commuteWith N.imageMap

theorem image_onto : Function.Surjective N.imageMap := N.action.left.rangeRestrict_surjective

theorem image_solvable : Group.IsSolvable N.action.left.range :=
  N.solvable

theorem central_normal (A : Subgroup N.G) [A.Normal] : (N.central A).Normal :=
  commuteWith_normal N.imageMap N.image_onto A

theorem image_mem (A : Subgroup N.G) (x : N.action.left.range) (hx : x ∈ A.map N.imageMap) :
    op _ x ∈ N.algebra A := by
  obtain ⟨g,hg,rfl⟩ := hx
  exact N.algebra_mem (A.inv_mem hg)

theorem commute_iff (x y : N.G) :
    N.imageMap y * N.imageMap x = N.imageMap x * N.imageMap y ↔
      Commute (N.action.act x) (N.action.act y) := by
  rw [← inv_inj,mul_inv_rev,mul_inv_rev,← map_inv,← map_inv,← GI.Linear.op_injective.eq_iff,
    map_mul,map_mul]
  change N.action.act x⁻¹⁻¹ * N.action.act y⁻¹⁻¹ = N.action.act y⁻¹⁻¹ * N.action.act x⁻¹⁻¹ ↔ _
  rw [inv_inv,inv_inv]
  rfl

theorem commuting_iff (A : Subgroup N.G) :
    N.action.Commuting A ↔ A ≤ N.central A := by
  exact ⟨fun h x hx => (commuteWith_iff _ _ _).mpr fun y hy =>
    (N.commute_iff x y).mpr (h x hx y hy),
    fun h x hx y hy => (N.commute_iff x y).mp ((commuteWith_iff _ _ _).mp (h hx) y hy)⟩

variable (s : List N.G)

def centralTest (g : N.G) : Bool :=
  let _ := N.coords.endomorphisms.decEq
  s.all fun x => decide (N.action.act g * N.action.act x = N.action.act x * N.action.act g)

theorem centralTest_iff (g : N.G) : N.centralTest s g ↔ g ∈ N.central (listGroup s) := by
  rw [centralTest,List.all_eq_true,central,commuteWith,Subgroup.mem_comap,listGroup,
    MonoidHom.map_closure,centralizer_closure,mem_centralizer_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    exact (N.commute_iff g x).mpr (h x hx)
  · intro h x hx
    exact (N.commute_iff g x).mp (h _ ⟨x,hx,rfl⟩)

def commutingTest : Bool := s.all (N.centralTest s)

theorem commutingTest_iff :
    N.commutingTest s ↔ listGroup s ≤ N.central (listGroup s) := by
  rw [commutingTest,List.all_eq_true]
  simp only [centralTest_iff]
  symm
  exact Subgroup.closure_le _

variable [DecidableEq P]

def compact (xs : List N.G) := compressWith (Sift.fastMember N.π N.points) xs

theorem compact_eq (xs : List N.G) : listGroup (N.compact xs) = listGroup xs :=
  (Sift.fastCompress_correct N.π N.faithful N.points N.full xs).1

theorem compact_length (xs : List N.G) : (N.compact xs).length ≤ Nat.card P * Nat.card P :=
  (Sift.fastCompress_correct N.π N.faithful N.points N.full xs).2

def contains (xs : List N.G) : Bool := xs.all (Sift.fastMember N.π N.points s)

theorem contains_iff (xs : List N.G) : N.contains s xs ↔ listGroup xs ≤ listGroup s := by
  rw [contains,List.all_eq_true]
  simp only [Sift.fastMember_correct N.π N.faithful N.points N.full s]
  symm
  exact Subgroup.closure_le _

def centralList : List N.G :=
  N.compact (smallGenerators (N.central (listGroup s)) (N.centralTest s) (N.centralTest_iff s)
    N.gens (N.dimension^29))

theorem centralList_eq (hi : (N.central (listGroup s)).index ≤ N.dimension^29) :
    listGroup (N.centralList s) = N.central (listGroup s) := by
  rw [centralList,N.compact_eq]
  exact (smallGenerators_spec _ _ _ _ _ N.generated hi).1

end GI.FiniteAlgebra.Dispatch.Frame
