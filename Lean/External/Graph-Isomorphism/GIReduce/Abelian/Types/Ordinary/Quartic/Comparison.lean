module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Relative

@[expose] public section

/-!
# The homogeneous comparison over a stabilizer

The copy on the local sites is computed from the support scan.
The joint quotient is used only to certify the denotation.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open scoped IsMulCommutative

variable {p d n t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G) [(listGroup s).Normal]
    (hs : N.action.Simple) (hn : 0 < N.dimension)
    (a : Labels N s)

include hs in
theorem comparison_model :
    ∃ D : Split.Model (localLinear a) (read a).ker, Function.Injective D.σ ∧
      finrank (ZMod p) D.U = degree a := by
  obtain ⟨σ,hi,hσ,m,hm,e,he⟩ := child a (semisimple_normal hs _)
  exact ⟨{ U := GI.Abelian.Types.simple a, σ := σ, simple := hσ, l := m, pos := hm, e := e, equivariant := he },
    hi,rfl⟩

theorem comparison_faithful :
    Function.Injective ((localLinear a).left.comp (read a).ker.subtype) := by
  have h : (localLinear a).left = GI.Abelian.Types.matrix a := by
    apply MonoidHom.ext
    intro g
    apply LinearEquiv.ext
    intro x
    change GI.Abelian.Types.matrix a g⁻¹⁻¹ x = GI.Abelian.Types.matrix a g x
    rw [inv_inv]
  rw [h]
  exact matrix_injective a

variable {Q X I M : Type} [Group Q] [Finite I] [DecidableEq X]
    [AddCommGroup M] [Module (ZMod p) M] {σ : LinearRight (ZMod p) N.G M}
    {L : GI.Abelian.Types.Layer σ N.action (listGroup s) I}
    {D : L.LocalPoints X} (r : D.Scan)
    (π : Projection (listGroup s) Q) (v : Q →* Equiv.Perm (Fin t))
    (hv : Function.Injective v)

def sitePerm : stabilizer a →* Equiv.Perm (Fin (r.site a).length) :=
  (r.siteNumber a).permCongrHom.toMonoidHom.comp (D.onSite (semisimple_normal hs _) a).toPerm

def localTop : stabilizer a →* Equiv.Perm (Fin t) := (v.comp π.π).comp (stabilizer a).subtype

include hv in
theorem localTop_kernel : (localTop N s a π v).ker = (topMap a).ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,topMap_kernel,localTop,
    MonoidHom.comp_apply,MonoidHom.comp_apply,← map_one v,hv.eq_iff,π.maps_one]
  rfl

include hv in
theorem support_kernel :
    (localTop N s a π v).ker ⊓ (sitePerm N s hs a r).ker ≤ (send a).ker := by
  intro g hg
  have ht : g ∈ (localTop N s a π v).ker := hg.1
  have hl : g ∈ (D.onSite (semisimple_normal hs _) a).toPerm.ker := by
    have h : g ∈ (sitePerm N s hs a r).ker := hg.2
    rw [MonoidHom.mem_ker,sitePerm,MonoidHom.comp_apply,← map_one
      (r.siteNumber a).permCongrHom.toMonoidHom] at h
    exact (r.siteNumber a).permCongrHom.injective h
  apply D.direct_kernel π (semisimple_normal hs _) v a hv
  apply (RightAction.ker_iff_fixed _ g).mpr
  rw [← RightAction.toPerm_ofPerm (localTop N s a π v)] at ht
  rintro (x | x)
  · exact congrArg Sum.inl ((RightAction.ker_iff_fixed _ _).mp ht x)
  · exact congrArg Sum.inr ((RightAction.ker_iff_fixed _ _).mp hl x)

variable [DecidableEq P]

def compareInput (hQ : GammaHat d Q) :
    Relative (frame N s hs hn a) (degree a) (r.site a).length t where
  G := Local a
  finite := Finite.of_surjective (send a) (joint a).rangeRestrict_surjective
  Q := Top a
  topFinite := Finite.of_surjective (topMap a) (topMap_onto a)
  denote := send a
  onto := (joint a).rangeRestrict_surjective
  bounded := π.joint_class N.action hQ N.bounded a
  top := read a
  projects := read_surjective a
  linear := localLinear a
  acts := localLinear_send a
  faithful := comparison_faithful N s a
  model := comparison_model N s hs a
  positive := degree_pos a
  output := localTop N s a π v
  localPart := sitePerm N s hs a r
  supported := support_kernel N s hs a r π v hv
  reads g := (MonoidHom.mem_ker (f := localTop N s a π v)).symm.trans
    ((SetLike.ext_iff.mp (localTop_kernel N s a π v hv) g).trans MonoidHom.mem_ker)
  roots := kernelRows N s a
  kernel := (kernelRows_exact N s a).trans (localTop_kernel N s a π v hv).symm

end GI.Vector.Affine.Frame.Types
