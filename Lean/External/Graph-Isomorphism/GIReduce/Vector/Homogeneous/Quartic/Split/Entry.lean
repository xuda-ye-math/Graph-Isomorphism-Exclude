module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Attachment
public import GIReduce.Algebra.Finite.Transport.Result

@[expose] public section

/-!
# Computing a table entry on the original cover

Kernel orbit representatives are found on the block labels. The child
works in the full stabilizer, so including its generators and shifting the
representative returns the entire fiber, even with an invisible kernel.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split
open Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)

open GI.FiniteAlgebra.Dispatch

variable [Fintype I] [DecidableEq I] (i j : I)

def candidates : List N.G :=
  Sift.orbitReps (A.onBlocks S) i A.roots

theorem candidates_length : (A.candidates S i).length ≤ Fintype.card I :=
  Sift.orbitReps_length _ _ _

def align : N.G :=
  ((A.candidates S i).find? fun g => decide ((A.onBlocks S).act i g = j)).getD 1

theorem align_spec :
    (A.onBlocks S).act i (A.align S i j) = j ∧ A.align S i j ∈ listGroup A.roots := by
  unfold align
  cases he : (A.candidates S i).find? (fun g => decide ((A.onBlocks S).act i g = j)) with
  | none =>
    obtain ⟨k,hk⟩ := A.model.choose.transitive S i j
    obtain ⟨g,hg⟩ := A.onto k.val
    have h : g ∈ listGroup A.roots := by
      rw [A.relative_kernel,MonoidHom.mem_ker,MonoidHom.comp_apply,hg]
      exact k.property
    obtain ⟨r,hr,he'⟩ := Sift.orbitReps_complete (A.onBlocks S) i A.roots h
    have hmove : (A.onBlocks S).act i g = j := by
      change S.τ.act i (A.denote g) = j
      rwa [hg]
    exact False.elim (List.find?_eq_none.mp he r hr (decide_eq_true (he'.trans hmove)))
  | some g =>
    have moved := List.find?_some he
    exact ⟨of_decide_eq_true moved,
      Sift.orbitReps_inside _ _ _ _ (List.mem_of_find?_eq_some he)⟩

variable (y : N.VectorPair)

abbrev left := S.column i y.source
abbrev right := S.wanted i (A.denote (A.align S i j)) y.target

theorem hit_iff (g : A.fix S i) :
    (A.restricted S i).act g (A.left S i y) = A.right S i j y ↔
      g.val * A.align S i j ∈ A.denote ⁻¹' S.table y.source y.target i j := by
  rw [← A.joint_action,Set.mem_preimage,map_mul]
  exact S.hit_iff A.topProjection y.source y.target (A.align_spec S i j).1
    (A.toStabilizer S i g)

theorem hits_image :
    (fun g : A.fix S i => g.val * A.align S i j) ''
        {g | (A.restricted S i).act g (A.left S i y) = A.right S i j y} =
      A.denote ⁻¹' S.table y.source y.target i j := by
  ext g
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (A.hit_iff S i j y z).mp hz
  intro hg
  have hmove : (A.onBlocks S).act i g = j := hg.1
  have h : g * (A.align S i j)⁻¹ ∈ A.fix S i := by
    change (A.onBlocks S).act i (g * (A.align S i j)⁻¹) = i
    rw [RightAction.act_mul,hmove]
    exact ((A.onBlocks S).act_eq_iff _ _ _).mp (A.align_spec S i j).1
  refine ⟨⟨_,h⟩,(A.hit_iff S i j y _).mpr ?_,inv_mul_cancel_right _ _⟩
  change g * (A.align S i j)⁻¹ * A.align S i j ∈ _
  rwa [inv_mul_cancel_right]

variable [DecidableEq P]

def cell (a : (A.blockFrame S i).Clipped) : N.Clipped where
  data := Result.shift (A.fix S i).subtype (A.align S i j) a.data
  short b hb := by
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hb
    simp only [List.length_map]
    exact a.short c hc

theorem cell_exact (a : (A.blockFrame S i).Clipped)
    (ha : answers a.data =
      {g | (A.restricted S i).act g (A.left S i y) = A.right S i j y}) :
    answers (A.cell S i j a).data = A.denote ⁻¹' S.table y.source y.target i j := by
  refine (Result.shift_exact (A.fix S i).subtype (A.align S i j) a.data).trans ?_
  exact (congrArg (Set.image (fun g : A.fix S i => g.val * A.align S i j)) ha).trans
    (A.hits_image S i j y)

end GI.Vector.Homogeneous.Relative
