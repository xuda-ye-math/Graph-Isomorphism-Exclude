module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Space
public import GITheory.Bound.Solvable.Cocycle
public import GIReduce.Vector.Affine.Cuts.Select

@[expose] public section

/-!
# The conjugation action and the chief criterion

The auxiliary frame only invokes invariant-subspace selection. Its
composition-factor parameter is the ambient permutation degree, with
no condition on the kernel of the original representation.
-/

namespace GI.Vector.Affine.Frame.Chief.Elementary

open GI.FiniteAlgebra GI.Faithful.Layer GI.ChiefStep
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {B : N.NormalNode} (e : Elementary N B)

def action := conjugate e.M (proj (B := B)) e.q

theorem act_val (g : N.G) (v : e.V) :
    (e.action.act g v).toMul.val =
      (proj (B := B) g)⁻¹ * v.toMul.val * proj (B := B) g := by
  change (MulAut.conjNormal (proj (B := B) g)⁻¹ v.toMul).val = _
  rw [MulAut.conjNormal_apply,inv_inv]

theorem vector_chief (hs : e.action.Simple) : ChiefStep B.group e.upper.group := by
  refine ⟨e.strict,?_⟩
  intro K hk hb hu
  let π := proj (B := B)
  let T := K.map π
  let D := T.subgroupOf e.M
  let W : Submodule (ZMod e.q) e.V := AddSubgroup.toZModSubmodule e.q D.toAddSubgroup
  have hn : T.Normal := hk.map _ (QuotientGroup.mk'_surjective B.group)
  have hinv (g : N.G) : W.map (e.action.act g) ≤ W := by
    rintro _ ⟨x,hx,rfl⟩
    change (e.action.act g x).toMul.val ∈ T
    rw [e.act_val]
    exact Subgroup.Normal.conj_mem' hn _ (show x.toMul.val ∈ T from hx) _
  have hc : T.comap π = K := by
    rw [show T = K.map π from rfl,Subgroup.comap_map_eq,show π.ker = B.group from
      QuotientGroup.ker_mk' _,sup_eq_left.mpr hb]
  rcases hs W hinv with h | h
  · left
    apply le_antisymm _ hb
    intro g hg
    have hg' : π g ∈ e.M := Subgroup.mem_map_of_mem _ (hu hg)
    let x : e.V := Additive.ofMul ⟨π g,hg'⟩
    have hx : x ∈ W := (show π g ∈ T from Subgroup.mem_map_of_mem _ hg)
    rw [h,Submodule.mem_bot] at hx
    have he : π g = 1 := congrArg (fun v : e.V => v.toMul.val) hx
    exact (QuotientGroup.ker_mk' B.group).le (MonoidHom.mem_ker.mpr he)
  · right
    apply le_antisymm hu
    intro g hg
    let x : e.V := Additive.ofMul ⟨π g,Subgroup.mem_map_of_mem _ hg⟩
    have hx : x ∈ W := h.ge Submodule.mem_top
    exact hc.le (show π g ∈ T from hx)

variable [DecidableEq P]

def frame : Frame.{0,0} e.q P (Fintype.card P) where
  G := N.G
  V := e.V
  π := N.π
  faithful := N.faithful
  points := N.points
  full := N.full
  gens := N.gens
  generated := N.generated
  action := e.action
  coords := e.coordinates
  bounded := GammaHat.of_surjective e.action.left.rangeRestrict
    e.action.left.rangeRestrict_surjective
    (GammaHat.of_injective N.π.toPerm N.faithful (GammaHat.perm le_rfl))

theorem positive : 0 < e.frame.dimension := by
  have := B.section_nontrivial e.upper e.strict
  exact e.frame.dimension_pos_iff.mpr (show Nontrivial e.V from inferInstance)

theorem width_le : e.frame.width ≤ Fintype.card P ^ 2 := by
  change max e.coordinates.gens.length e.coordinates.tests.length ≤ _
  rw [e.sizes.1,e.sizes.2,max_self]
  exact e.upper.short

end GI.Vector.Affine.Frame.Chief.Elementary
