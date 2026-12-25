module

public import GITheory.LogSquared.Positions.ProbeRow
public import GITheory.LogSquared.Positions.Tuple
public import GITheory.Position.Algebra.Family

@[expose] public section

/-!
# Orbit detection and separation for the actual collection of frame rows
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Named
variable {G I : Type} [Group G] (A : Named G I)

open GI.Position
def tests (r m : ℕ) : Set (Subgroup G) := {L | ∃ x, A.allowed r m x ∧ A.row x = L}

variable [Finite G] [Fintype I] {r m : ℕ} (Y : Subgroup G) [Group.IsPerfect Y]
    (hm : A.movement Y ≤ 4*r) (hc : A.Central) (ht : A.tupleBound m)

include hm hc ht in
theorem detects : Detects.{0} Y (A.tests r m) := by
  intro Z ρ z hit
  let x := A.witness Y
  have hx : A.length x ≤ 4*r := (A.witness_length Y).trans_le hm
  let L := A.row x
  have comm : ∀ y ∈ Y, ∀ l ∈ L, Commute y l := A.commutes Y hc
  let a := Joint.left Y L ρ z comm
  let b := Joint.right Y L ρ z comm
  have ha : Function.Surjective a := Joint.onto Y L ρ z comm
    (hit L ⟨x,A.base_allowed x hx m,rfl⟩)
  have he : (L.subtype.comp b).ker = b.ker := by
    ext g
    simp only [MonoidHom.mem_ker,MonoidHom.comp_apply]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  apply Joint.fixed Y L ρ z comm
  change b.ker.map a = ⊤
  rw [← he]
  apply A.kernel_projects _ a hc ht ha
  intro i l hl y
  obtain ⟨u,hu,hu'⟩ := hit _ ⟨_,A.probe_allowed x hx i l hl,rfl⟩ y.val y.property
  have hL : u ∈ L := ((A.probe_iff x i l u).mp hu).1
  obtain ⟨g,hg,hb⟩ := Joint.witness Y L ρ z comm y ⟨u,hL⟩ hu'
  refine ⟨g,?_,hg⟩
  change ∀ v ∈ l, (A.action i).act (b g).val v = v
  have hb' : b g = (⟨u,hL⟩ : L)⁻¹ := hb
  rw [hb']
  exact ((A.probe_iff x i l u⁻¹).mp ((A.row _).inv_mem hu)).2

include hm hc ht in
theorem frame_separation {R : Type} [Ring R] [Finite R] (D : UnitSection G R)
    (h : ∀ x, A.allowed r m x → ∀ y ∈ Y, (D.s y : R) ∈ D.span (A.row x)) :
    ∀ y ∈ Y, ∃ u : D.Bˣ, (D.s y : R) = ((u : D.B) : R) := by
  have hx := A.base_allowed (A.witness Y) ((A.witness_length Y).trans_le hm) m
  apply D.separate_family (A.detects Y hm hc ht) ⟨_,hx,rfl⟩ (A.commutes Y hc)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

end Named

end GI.LogSquared.Positions
end

