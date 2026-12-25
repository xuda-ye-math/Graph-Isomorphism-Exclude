module

public import GITheory.LogSquared.Positions.LockedRow

@[expose] public section

/-!
# Perfect images survive the intersection of all single-coordinate kernels
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open GI.Position
variable {G I Q : Type} [Group G] [Group Q] (A : Named G I) (f : G →* Q)

variable [Fintype I] (Y : Subgroup G) [Group.IsPerfect Y] {r : ℕ}
    (hg : A.movement Y ≤ 4*r) (hj : JointFaithful A f)
include hg hj

theorem locked_detects : Detects.{0} Y (rows A f r) := by
  intro Z ρ z hit
  let x := A.witness Y
  have hx : A.length x ≤ 4*r := (A.witness_length Y).trans_le hg
  let L := locked A f x
  have comm : ∀ y ∈ Y, ∀ l ∈ L, Commute y l := locked_commute A f Y hj
  let a := Joint.left Y L ρ z comm
  let b := Joint.right Y L ρ z comm
  have ha : Function.Surjective a := Joint.onto Y L ρ z comm
    (hit L ⟨x,hx,none,rfl⟩)
  let N := fun i => (kernel A i).comap (L.subtype.comp b)
  have hN (i : I) : (N i).map a = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨u,hu,hu'⟩ := hit _ ⟨x,hx,some i,rfl⟩ y.val y.property
    have hL : u ∈ L := hu.1
    obtain ⟨g,hg',hb⟩ := Joint.witness Y L ρ z comm y ⟨u,hL⟩ hu'
    refine ⟨g,?_,hg'⟩
    change (b g).val ∈ kernel A i
    have hb' : b g = (⟨u,hL⟩ : L)⁻¹ := hb
    rw [hb']
    exact (kernel A i).inv_mem hu.2
  have he := Simple.normal_images a ha N Set.univ (Set.finite_univ)
    (fun _ _ => inferInstance) (fun i _ => hN i)
  apply Joint.fixed Y L ρ z comm
  change b.ker.map a = ⊤
  refine top_unique (he.ge.trans (Subgroup.map_mono ?_))
  intro g h
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  apply hj
  · exact MonoidHom.mem_ker.mp (b g).property.2
  intro i
  exact (Test.ker_iff (A.action i) _).mp
    (show (b g).val ∈ kernel A i from mem_iInf.mp (mem_iInf.mp h i) (Set.mem_univ _))

theorem locked_separation [Finite G] {R : Type} [Ring R] [Finite R] (D : UnitSection G R)
    (h : ∀ x, A.length x ≤ 4*r → ∀ i, ∀ y ∈ Y, (D.s y : R) ∈ D.span (testRow A f x i)) :
    ∀ y ∈ Y, ∃ u : D.Bˣ, (D.s y : R) = ((u : D.B) : R) := by
  have hx := (A.witness_length Y).trans_le hg
  apply D.separate_family (locked_detects A f Y hg hj)
    (show locked A f (A.witness Y) ∈ rows A f r from ⟨_,hx,none,rfl⟩)
    (locked_commute A f Y hj)
  rintro _ ⟨x,hx',i,rfl⟩
  exact h x hx' i

end Mixed

end GI.LogSquared.Positions
end

