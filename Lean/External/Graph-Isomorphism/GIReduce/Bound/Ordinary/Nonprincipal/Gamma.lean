module

public import GIReduce.Bound.Ordinary.Nonprincipal.Kernels

@[expose] public section

/-!
# The affine images of the actual top kernel

Invisibility on a row preserves its complete affine condition, even
when the next element moves the row. The kernels are conjugate under
this motion before any further restriction of the top.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

def orbitGamma : listGroup s →* Equiv.Perm ((w.orbitSystem s).Component O) :=
  (w.orbitAffine s O).toPerm.comp (w.orbit_inclusion s O)

abbrev OrbitImage := (w.orbitGamma s O).range

instance orbitImage_finite : Finite (w.OrbitImage s O) :=
  Finite.of_surjective _ (w.orbitGamma s O).rangeRestrict_surjective

theorem orbit_silent (h : listGroup s) (g : N.G) (hh : h ∈ (w.orbitGamma s O).ker) :
    h.val * g ∈ (w.orbitSystem s).table x.target O ((w.orbitLayer s).action.act O g) ↔
      g ∈ (w.orbitSystem s).table x.target O ((w.orbitLayer s).action.act O g) := by
  have hf := ((w.orbitAffine s O).ker_iff_fixed _).mp
    (show w.orbit_inclusion s O h ∈ (w.orbitAffine s O).toPerm.ker from hh) 0
  change ((w.orbitSystem s).localLinear O).act _ 0 +
    (w.orbitSystem s).localOffset O (w.orbit_inclusion s O h) = 0 at hf
  rw [map_zero,zero_add] at hf
  have hm : x.f h.val ∈ (w.orbitSystem s).window O :=
    (Submodule.Quotient.mk_eq_zero _).mp hf
  have ht := (w.orbitSystem s).moves_window O g hm
  change (w.orbitLayer s).action.act O (h.val * g) = _ ∧ _ ↔
    (w.orbitLayer s).action.act O g = _ ∧ _
  rw [RightAction.act_mul,w.orbit_fixed s O h.property,and_iff_right rfl,and_iff_right rfl,
    x.cocycle,add_sub_assoc]
  exact Submodule.add_mem_iff_right _ ht

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
include hs hn

theorem orbitGamma_kernel (h : listGroup s) :
    h ∈ (w.orbitGamma s O).ker ↔
      ∀ v ∈ (w.orbitSystem s).piece O, N.action.act h.val v = v :=
  w.orbit_kernel_iff s O hs hn (w.orbit_inclusion s O h)

theorem orbitGamma_move (g : N.G) (h : listGroup s) :
    h ∈ (w.orbitGamma s O).ker ↔
      MulAut.conjNormal g⁻¹ h ∈ (w.orbitGamma s ((w.orbitLayer s).action.act O g)).ker := by
  rw [w.orbitGamma_kernel s O hs hn,w.orbitGamma_kernel s _ hs hn]
  have he (v : N.V) : N.action.act (MulAut.conjNormal g⁻¹ h).val (N.action.act g v) =
      N.action.act g (N.action.act h.val v) := by
    rw [MulAut.conjNormal_apply,inv_inv,← N.action.act_mul,← N.action.act_mul,← mul_assoc,
      mul_inv_cancel_left]
  change _ ↔ ∀ v ∈ (w.orbitSystem s).piece ((w.orbitSystem s).labels.act O g), _
  rw [← (w.orbitSystem s).moves_piece]
  constructor
  · rintro hh _ ⟨v,hv,rfl⟩
    rw [he,hh _ hv]
  · intro hh v hv
    exact (N.action.bijective g).1 ((he v).symm.trans (hh _ ⟨v,hv,rfl⟩))

theorem orbitImage_iso (D : w.Orbit s) : Nonempty (w.OrbitImage s O ≃* w.OrbitImage s D) := by
  let g := w.orbitSend s O D
  let m : MulAut (listGroup s) := MulAut.conjNormal g⁻¹
  let f := w.orbitGamma s D
  have he : (w.orbitGamma s O).ker = (f.comp m.toMonoidHom).ker := by
    apply SetLike.ext
    intro h
    have ht := w.orbitGamma_move s O hs hn g h
    rw [show (w.orbitLayer s).action.act O g = D from w.orbitSend_spec s O D] at ht
    exact ht
  have hr : (f.comp m.toMonoidHom).range = f.range := by
    have hm : m.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr m.surjective
    rw [MonoidHom.range_comp,hm,Subgroup.map_top]
  obtain ⟨e⟩ := GI.Abelian.Types.images_equiv _ _ he
  exact ⟨e.trans (MulEquiv.subgroupCongr hr)⟩

end GI.Vector.Affine.Job.Seed
