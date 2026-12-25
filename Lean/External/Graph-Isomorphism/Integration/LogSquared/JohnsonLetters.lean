module
public import Integration.LogSquared.JohnsonOverlap

/-! # The one-coordinate action on singleton subsets contains all even permutations -/

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace GI.Verification.Johnson

open GI.Degree GI.Cited Equiv MulAction
variable {α : Type} {q k r : ℕ} {P : Subgroup (Perm α)} {e : α ≃ JohnsonTuple q k r}

private def singletons (q : ℕ) : Fin q ≃ JohnsonTuple q 1 1 :=
  Equiv.ofBijective (fun a _ => ⟨{a},by simp⟩) (by
    constructor
    · intro x y h
      have he : ({x} : Finset (Fin q)) = {y} := congrArg Subtype.val (congrFun h 0)
      exact Finset.singleton_inj.mp he
    · intro x
      obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (x 0).property
      refine ⟨a,funext fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      exact Subtype.ext ha.symm)

private theorem singletons_map (p : Perm (Fin q)) (i : Fin q) :
    tupleHom q 1 1 (fun _ => p) (singletons q i) = singletons q (p i) := by
  ext j : 1
  apply Subtype.ext
  change ({i} : Finset (Fin q)).map p.toEmbedding = {p i}
  simp

private theorem contains [Fintype α] [DecidableEq α] {e : α ≃ JohnsonTuple q 1 1}
    (str : WreathStructure P e) : alternatingGroup α ≤ P := by
  intro g hg
  let f := (singletons q).trans e.symm
  let h := f.symm.permCongr g
  have hh : h ∈ alternatingGroup (Fin q) := by
    rw [Perm.mem_alternatingGroup,Perm.sign_permCongr]
    exact Perm.mem_alternatingGroup.mp hg
  apply str.alt_le
  refine ⟨fun _ => h,fun _ _ => hh,?_⟩
  apply Equiv.ext
  intro x
  obtain ⟨i,rfl⟩ := f.surjective x
  change e.symm (tupleHom q 1 1 (fun _ => h) (e (e.symm (singletons q i)))) = g (f i)
  rw [e.apply_symm_apply,singletons_map]
  change f (f.symm (g (f i))) = _
  rw [f.apply_symm_apply]

public theorem alternating [Fintype α] [DecidableEq α] (str : WreathStructure P e)
    (two : IsMultiplyPretransitive P α 2)
    (hk : 1 ≤ k) (hkq : 2*k < q) (hr : 1 ≤ r) : alternatingGroup α ≤ P := by
  have hr' := oneCoordinate str two hk (by omega) hr
  have hk' := singleton str two hk hkq hr
  subst k r
  exact contains str

end GI.Verification.Johnson
end
