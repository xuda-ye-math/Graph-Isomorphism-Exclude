module
public import Workspace.Degree.JohnsonWreath
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-! # Pair orbits in Maróti's product case -/

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace GI.Verification.Johnson

open GI.Degree GI.Cited Equiv MulAction
variable {α : Type} {q k r : ℕ} {P : Subgroup (Perm α)} {e : α ≃ JohnsonTuple q k r}


/-- A two-transitive group cannot preserve a relation which
holds on some ordered pairs of distinct letters but not on others. -/
public theorem move (str : WreathStructure P e)
    (two : IsMultiplyPretransitive P α 2)
    {x y z w : JohnsonTuple q k r} (h : x ≠ y) (l : z ≠ w) :
    ∃ (σ : Perm (Fin r)) (a : Fin r → Perm (Fin q)), ∀ i,
      kSetPerm (a i) (x (σ i)) = z i ∧ kSetPerm (a i) (y (σ i)) = w i := by
  obtain ⟨g,hg,kg⟩ := is_two_pretransitive_iff.mp two
    (e.symm.injective.ne h) (e.symm.injective.ne l)
  obtain ⟨σ,a,ha⟩ := str.mem_wreath g.val g.property
  refine ⟨σ,a,fun i => ?_⟩
  change g.val (e.symm x) = e.symm z at hg
  change g.val (e.symm y) = e.symm w at kg
  have h₁ := congrFun (ha (e.symm x)) i
  have h₂ := congrFun (ha (e.symm y)) i
  rw [hg,e.apply_symm_apply,e.apply_symm_apply] at h₁
  rw [kg,e.apply_symm_apply,e.apply_symm_apply] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

public theorem oneCoordinate (str : WreathStructure P e)
    (two : IsMultiplyPretransitive P α 2)
    (hk : 1 ≤ k) (hkq : k < q) (hr : 1 ≤ r) : r = 1 := by
  by_contra bad
  have : Nontrivial (JohnsonSet q k) := johnsonSet_nontrivial hk hkq
  obtain ⟨a,b,hab⟩ := exists_pair_ne (JohnsonSet q k)
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  let x : JohnsonTuple q k r := fun _ => a
  let y : JohnsonTuple q k r := fun _ => b
  let z : JohnsonTuple q k r := fun t => if t = i then b else a
  have h : x ≠ y := fun he => hab (congrFun he i)
  have l : x ≠ z := fun he => hab (by simpa [x,z] using congrFun he i)
  obtain ⟨σ,f,H⟩ := move str two h l
  have he := (H j).1.trans (show x j = z j from by simp [x,z,show j ≠ i by simp [i,j]])
  exact hab ((kSetPerm (f j)).injective (he.trans (H j).2.symm))

end GI.Verification.Johnson
end
