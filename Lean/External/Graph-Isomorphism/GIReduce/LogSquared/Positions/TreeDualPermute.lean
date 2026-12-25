module

public import GIReduce.LogSquared.Positions.TreeDualSum
public import GITheory.Group.Simple.Diagonal

@[expose] public section

/-!
# Encode automorphisms by their source coordinate and a local automorphism
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Function GI.Simple
variable {E I : Type} [Group E] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (p : E →* ∀ i, T i) (ho : Surjective p) (hz : p.ker ≤ center E)

omit [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)] in
include ho in
theorem onto_coord (i : I) : Surjective ((Pi.evalMonoidHom T i).comp p) := by
  classical
  intro y
  obtain ⟨x,hx⟩ := ho (Pi.mulSingle i y)
  exact ⟨x,by change p x i = y; rw [hx,Pi.mulSingle_eq_same]⟩

include ho hz in
theorem coord_source [Finite I] (a : MulAut E) (i : I) :
    ∃ j, ∃ e : T j ≃* T i, ∀ x, e (p x j) = p (a x) i := by
  let q := fun k => (Pi.evalMonoidHom T k).comp p
  let u := (q i).comp a.toMonoidHom
  have hs : Surjective u := (onto_coord p ho i).comp a.surjective
  have hk : (⨅ k ∈ (Set.univ : Set I), (q k).ker) ≤ u.ker := by
    intro x hx
    have hc : x ∈ center E := hz (MonoidHom.mem_ker.mpr (funext fun k =>
      mem_iInf.mp (mem_iInf.mp hx k) (Set.mem_univ _)))
    have ht : u x ∈ center (T i) := by
      apply mem_center_iff.mpr
      intro y
      obtain ⟨b,rfl⟩ := hs y
      rw [← map_mul,← map_mul,mem_center_iff.mp hc b]
    rwa [center_bot,mem_bot,← MonoidHom.mem_ker] at ht
  obtain ⟨j,_,hj⟩ := factors_kernel u hs q _ Set.finite_univ hk
  exact ⟨j,equiv_of_kernel_le (q j) (onto_coord p ho j) u hs hj⟩

def reference (T : I → Type) [∀ i, Group (T i)] (j i : I) (x : T j) : T i := by
  classical
  exact if h : Nonempty (T j ≃* T i) then Classical.choice h x else 1

include ho hz in
theorem coord_code [Finite I] (a : MulAut E) (i : I) :
    ∃ c : I × MulAut (T i), ∀ x, c.2 (reference T c.1 i (p x c.1)) = p (a x) i := by
  classical
  obtain ⟨j,e,he⟩ := coord_source p ho hz a i
  let h : Nonempty (T j ≃* T i) := ⟨e⟩
  refine ⟨⟨j,(Classical.choice h).symm.trans e⟩,fun x => ?_⟩
  simp only [reference,dite_eq_left h,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,he]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

