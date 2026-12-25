module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Lift
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Action

@[expose] public section

/-!
# Pulling a proper invariant subspace back to a smaller elementary interval

Use just one nonzero row of the cut. Its lifted normal closure over the
denominator is strictly larger than the denominator and still lies in
the inverse image of the proper subspace.
-/

namespace GI.Vector.Affine.Frame.Chief.Elementary

open GI.FiniteAlgebra GI.ChiefStep Subgroup
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {B : N.NormalNode} (e : Elementary N B)

def restrict (U : N.NormalNode) (h : B.group < U.group) (hle : U.group ≤ e.upper.group) :
    Elementary N B where
  upper := U
  strict := h
  q := e.q
  prime := e.prime
  small := e.small
  comm := isMulCommutative_anti (map_mono (f := proj (B := B)) hle)
  powers x := by
    let i := inclusion (show sectionGroup B.group U.group ≤ e.M from map_mono hle)
    apply inclusion_injective
    rw [map_pow,map_one]
    exact e.powers (i x)

variable [DecidableEq P] (C : e.frame.Cut)

def point : {x : e.V // x ∈ C.U ∧ x ≠ 0} := by
  match h : Nonunit.witness e.frame.coords C.rows with
  | none => exact False.elim (C.nonzero (Nonunit.witness_none _ h))
  | some x =>
    obtain ⟨hx,hn⟩ := Nonunit.witness_some _ h
    exact ⟨x,Submodule.subset_span hx,hn⟩

def cutGroup : Subgroup (N.G ⧸ B.group) :=
  let D : Subgroup e.M := Subgroup.toAddSubgroup.symm C.U.toAddSubgroup
  D.map e.M.subtype

theorem cut_normal : (e.cutGroup C).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ a
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective B.group a
  let v : e.V := Additive.ofMul x
  have hv : e.action.act g⁻¹ v ∈ C.U :=
    (C.stable g⁻¹).le (Submodule.mem_map_of_mem (show v ∈ C.U from hx))
  refine ⟨_,hv,?_⟩
  change (e.action.act g⁻¹ v).toMul.val = _
  rw [e.act_val,map_inv,inv_inv]
  rfl

theorem cut_proper : ¬ e.M ≤ e.cutGroup C := by
  intro h
  apply C.proper
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hx : x.toMul.val ∈ e.cutGroup C := h x.toMul.property
  exact (Subgroup.mem_map_iff_mem e.M.subtype_injective).mp hx

def descend : {z : Elementary N B // z.upper.group < e.upper.group} := by
  let x := e.point C
  let a := e.lift x.val
  let U := B.grow N.domain N.gens N.generated a.val
  have he : proj (B := B) a.val = x.val.toMul.val := congrArg Subtype.val (e.lift_spec x.val)
  have hne : a.val ∉ B.group := by
    intro h
    apply x.property.2
    apply Additive.toMul.injective
    apply Subtype.ext
    exact he.symm.trans (MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' B.group).ge h))
  have hl : B.group < U.group := lt_of_le_not_ge le_sup_left
    (fun h => hne (h (B.grow_mem N.domain N.gens N.generated _)))
  have hu : U.group ≤ e.upper.group :=
    B.grow_le N.domain N.gens N.generated _ e.strict.le a.property
  refine ⟨e.restrict U hl hu,lt_of_le_not_ge hu ?_⟩
  intro h
  let π := proj (B := B)
  have := e.cut_normal C
  have hb : B.group ≤ (e.cutGroup C).comap π :=
    (QuotientGroup.ker_mk' B.group).ge.trans (π.ker_le_comap _)
  have ha : a.val ∈ (e.cutGroup C).comap π := ⟨x.val.toMul,x.property.1,he.symm⟩
  exact e.cut_proper C ((Subgroup.map_le_iff_le_comap).mpr
    (h.trans (B.grow_le N.domain N.gens N.generated _ hb ha)))

end GI.Vector.Affine.Frame.Chief.Elementary
