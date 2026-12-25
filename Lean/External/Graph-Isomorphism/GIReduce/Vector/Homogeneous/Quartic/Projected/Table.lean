module

public import GIReduce.Vector.Homogeneous.Quartic.Projected.Entry

@[expose] public section

/-!
# The synchronized top request

There is one row for each block. Numbering the rows transports the
rectangle rule and does not change the set of solutions. Only the
compatibility proof uses the promise on the original cells.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P] [Fintype I] [AttachmentOrder I]
    [DecidableEq P] [DecidableEq I] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)
    (a : I → I → N.Clipped) {y : N.VectorPair}

theorem projectCompatible (h : A.ExactCells S y a) :
    Compatible (A.newBlocks S) (A.projectEntries S a) := by
  constructor
  · intro i j g hg
    exact ((A.projectEntries_iff S a h i j g).mp hg).1
  intro i i' j j' b c r hb hc hr
  obtain ⟨mb,g,hg,eg⟩ := (A.projectEntries_iff S a h i j b).mp hb
  obtain ⟨mc,k,hk,ek⟩ := (A.projectEntries_iff S a h i' j c).mp hc
  obtain ⟨mr,l,hl,el⟩ := (A.projectEntries_iff S a h i' j' r).mp hr
  apply (A.projectEntries_iff S a h i j' _).mpr
  refine ⟨(A.newBlocks S).act_ternary mb mc mr,g*k⁻¹*l,?_,?_⟩
  · rw [h] at hg hk hl ⊢
    rw [Set.mem_preimage,map_mul,map_mul,map_inv]
    exact (S.compatible y.source y.target).ternary hg hk hl
  simp only [map_mul,map_inv,eg,ek,el]

variable (e : I ≃ Fin (Fintype.card I))

def projectAction : RightAction (A.visible S).range (Fin (Fintype.card I)) where
  act i z := e ((A.newBlocks S).act (e.symm i) z)
  act_one i := by rw [RightAction.act_one,e.apply_symm_apply]
  act_mul i g b := by rw [RightAction.act_mul,e.symm_apply_apply]

def projectInput (h : A.ExactCells S y a) : Tables.Input (A.visible S).range where
  rows := Fintype.card I
  action := A.projectAction S e
  cell i j := A.projectCells S a (e.symm i) (e.symm j)
  compatible := by
    have hc := A.projectCompatible S a h
    constructor
    · intro i j z hz
      exact (congrArg e (hc.moves (i := e.symm i) (j := e.symm j) hz)).trans
        (e.apply_symm_apply j)
    intro i i' j j' g k l hg hk hl
    exact hc.ternary (i := e.symm i) (i' := e.symm i') (j := e.symm j) (j' := e.symm j')
      hg hk hl

theorem projectInput_eq (h : A.ExactCells S y a) :
    (A.projectInput S a e h).solutions = Matches (A.newBlocks S) (A.projectEntries S a) := by
  ext g
  change (∀ i, g ∈ A.projectEntries S a (e.symm i)
    (e.symm (e ((A.newBlocks S).act (e.symm i) g)))) ↔ _
  simp only [e.symm_apply_apply]
  exact ⟨fun hg i => by simpa only [e.symm_apply_apply] using hg (e i),fun hg i => hg _⟩

theorem projectInput_rows (h : A.ExactCells S y a) :
    (A.projectInput S a e h).rows = Fintype.card I := rfl

theorem projectInput_short (h : A.ExactCells S y a) :
    ∀ i j c, (A.projectInput S a e h).cell i j = some c →
      c.generators.length ≤ (t + Fintype.card I)^2 :=
  fun i j => A.projectCells_short S a (e.symm i) (e.symm j)

end GI.Vector.Homogeneous.Relative
