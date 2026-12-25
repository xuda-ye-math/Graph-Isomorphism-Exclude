module

public import GIReduce.Vector.Homogeneous.Quartic.Projected.Table
public import GIReduce.Vector.Homogeneous.Quartic.Split.Entry

@[expose] public section

/-!
# Transporting local kernel generators to a fixed block

The old top kernel of a cell subgroup fixes its source label.
Conjugating by the chosen alignment expresses all the lists in
one stabilizer, without duplicating or enumerating its elements.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    [DecidableEq P] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)
    (a : I → I → N.Clipped) {y : N.VectorPair} (h : A.ExactCells S y a)

include h in
theorem projectKernel_le (i j : I) :
    listGroup (A.projectKernel (a i j)) ≤ A.output.ker ⊓ A.fix S i := by
  cases hb : (a i j).data with
  | none =>
    rw [projectKernel,N.domain.reduce_eq,hb]
    simp [listGroup]
  | some c =>
    have move : ∀ g ∈ RightSet (listGroup c.generators) c.rep, (A.onBlocks S).act i g = j := by
      change ∀ g ∈ answers (some c), _
      rw [← hb,h]
      exact fun _ hg => hg.1
    have hr := move c.rep (mem_rightSet_self _ _)
    rw [A.projectKernel_eq _ hb]
    intro g hg
    have he := move (g*c.rep) ((mul_mem_rightSet _ _ _).mpr hg.1)
    rw [RightAction.act_mul] at he
    refine ⟨hg.2,?_⟩
    change (A.onBlocks S).act i g = i
    simpa only [RightAction.act_inv] using
      congrArg (fun k => (A.onBlocks S).act k c.rep⁻¹) (he.trans hr.symm)

variable [Fintype I] [DecidableEq I] (o i j : I)

def projectTransport :
    listGroup (A.projectKernel (a i j)) →* (A.blockTop S o).ker where
  toFun g :=
    let hg := A.projectKernel_le S a h i j g.property
    let v := A.align S o i
    ⟨⟨v * g.val * v⁻¹,by
      have hf : (A.onBlocks S).act i g.val = i := hg.2
      have hm : (A.onBlocks S).act o v = i := (A.align_spec S o i).1
      change (A.onBlocks S).act o (v*g.val*v⁻¹) = o
      rw [RightAction.act_mul,RightAction.act_mul,hm,hf,← hm,RightAction.act_inv]⟩,by
      change A.output (v*g.val*v⁻¹) = 1
      rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp hg.1,mul_one,mul_inv_cancel]⟩
  map_one' := Subtype.ext (Subtype.ext (map_one (MulAut.conj (A.align S o i))))
  map_mul' x y := Subtype.ext (Subtype.ext (map_mul (MulAut.conj (A.align S o i)) x.val y.val))

def projectAtBase : List (A.blockTop S o).ker :=
  (asMembers _ (A.projectKernel (a i j)) rfl).map (A.projectTransport S a h o i j)

theorem projectAtBase_short :
    (A.projectAtBase S a h o i j).length ≤ (Fintype.card P)^2 := by
  rw [projectAtBase,List.length_map,asMembers,List.length_map,List.length_attach]
  exact A.projectKernel_short _

theorem projectAtBase_map :
    (A.projectAtBase S a h o i j).map (fun g => g.val.val) =
      (A.projectKernel (a i j)).map (MulAut.conj (A.align S o i)) := by
  rw [projectAtBase,asMembers,List.map_map,List.map_map]
  exact List.attach_map_val (l := A.projectKernel (a i j)) (f := MulAut.conj (A.align S o i))

theorem projectAtBase_iff (k : (A.blockTop S o).ker) :
    k ∈ listGroup (A.projectAtBase S a h o i j) ↔
      (A.align S o i)⁻¹ * k.val.val * A.align S o i ∈ listGroup (A.projectKernel (a i j)) := by
  let v := A.align S o i
  rw [projectAtBase,listGroup_map,asMembers_generated,Subgroup.map_top,MonoidHom.mem_range]
  constructor
  · rintro ⟨g,rfl⟩
    change v⁻¹ * (v * g.val * v⁻¹) * v ∈ _
    rw [mul_assoc v,inv_mul_cancel_left,inv_mul_cancel_right]
    exact g.property
  intro hk
  refine ⟨⟨_,hk⟩,Subtype.ext (Subtype.ext ?_)⟩
  change v * (v⁻¹ * k.val.val * v) * v⁻¹ = k.val.val
  rw [mul_assoc v⁻¹,mul_inv_cancel_left,mul_inv_cancel_right]

end GI.Vector.Homogeneous.Relative
