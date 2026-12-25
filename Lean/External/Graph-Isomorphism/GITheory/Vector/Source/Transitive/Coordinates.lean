module

public import GITheory.Vector.Source.Transitive.Outer
public import GITheory.Group.Height.Outer.Index

@[expose] public section

/-!
# Transport between the simple positions of a minimal normal subgroup

A nonzero element supported on a single factor must be detected in
each position by some conjugate. This proves transitivity on positions.
The property of inducing an inner automorphism at one position is
carried to the matching property at the transported position.
-/

namespace GI.Vector.Source

open Simple Subgroup

variable {G I S : Type} [Group G] [Group S] [IsSimpleGroup S] [Group.IsPerfect S]
    {M : Subgroup G} [M.Normal] (e : M ≃* (I → S))

theorem positions_transitive (hm : MinimalNormal M) (i j : I) :
    ∃ g, indexPerm e g i = j := by
  obtain ⟨a,ha⟩ := exists_ne (1 : S)
  obtain ⟨y,hy,he⟩ := factor_value i a
  let p := (Pi.evalMonoidHom (fun _ : I => S) j).comp e.toMonoidHom
  have hp : Function.Surjective p := fun t => ⟨e.symm (fun _ => t),by simp [p]⟩
  by_contra! h
  have hz : e.symm y = 1 := by
    apply hm.separates p hp
    intro g
    have hmem := (moves_factorPerm (conjugation e g) i y).mp hy
    exact mem_factor.mp hmem j (Ne.symm (h g))
  apply ha
  rw [← he,← e.apply_symm_apply y,hz,map_one]
  rfl

noncomputable abbrev onOuter (i : I) := (outerCoordinate i).comp (fixedMap e)

private theorem outer_kernel_iff (i : I) (x : (indexPerm e).ker) :
    x ∈ (onOuter e i).ker ↔
      ∃ t : I → S, ∀ y : I → S, conjugation e x.val y i = (t * y * t⁻¹) i := by
  change QuotientGroup.mk' (inner S) (coordinateAut i (fixedMap e x)) = 1 ↔ _
  refine (QuotientGroup.eq_one_iff (N := inner S) (coordinateAut i (fixedMap e x))).trans ?_
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun _ => a,fun y => ?_⟩
    change (fixedMap e x).val y i = _
    rw [← coordinateAut_eval,← ha]
    rfl
  rintro ⟨t,ht⟩
  refine ⟨t i,MulEquiv.ext fun a => ?_⟩
  exact (ht (fun _ => a)).symm

private theorem move_outer {i : I} (x : (indexPerm e).ker)
    (hx : x ∈ (onOuter e i).ker) (g : G) :
    MulAut.conjNormal g x ∈ (onOuter e (indexPerm e g i)).ker := by
  obtain ⟨t,ht⟩ := (outer_kernel_iff e i x).mp hx
  refine (outer_kernel_iff e _ _).mpr ⟨conjugation e g t,?_⟩
  intro y
  obtain ⟨z,rfl⟩ := (conjugation e g).surjective y
  have he := (moves_factorPerm (conjugation e g) i).coordinate_eq _ _ (ht z)
  rw [MulAut.conjNormal_apply,map_mul,map_mul,map_inv,MulAut.mul_apply,MulAut.mul_apply,
    MulAut.inv_apply_self]
  rw [map_mul,map_mul,map_inv] at he
  exact he

/-- Once a simple image survives on the position kernel, it descends
through every outer coordinate. -/
theorem through_outer [Finite I] (hm : MinimalNormal M) (i : I)
    {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (p : G →* T) (hp : Function.Surjective p) (hM : M ≤ p.ker)
    (hZ : centralizer (M : Set G) ≤ p.ker) (hk : ¬ (indexPerm e).ker ≤ p.ker) :
    (onOuter e i).ker ≤ (p.comp (indexPerm e).ker.subtype).ker := by
  obtain ⟨j,q,_,hq⟩ := (Height.OuterBudget.index_or_coordinate e p hp hM hZ).resolve_left hk
  obtain ⟨g,hg⟩ := positions_transitive e hm i j
  intro x hx
  have hy := move_outer e x hx g
  rw [hg] at hy
  let y := (MulAut.conjNormal g : MulAut (indexPerm e).ker) x
  have he : (onOuter e j).rangeRestrict y = 1 := Subtype.ext hy
  have h : g * x.val * g⁻¹ ∈ p.ker := by
    change p y.val = 1
    rw [← hq]
    exact (congrArg q he).trans q.map_one
  have hh := p.normal_ker.conj_mem' _ h g
  simpa [mul_assoc] using hh

end GI.Vector.Source
