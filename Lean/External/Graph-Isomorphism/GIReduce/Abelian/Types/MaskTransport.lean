module

public import GIReduce.Abelian.Types.MaskConjugate
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Layout

@[expose] public section

/-!
# Covariance on the numbered direct chart

The top label action fixes the extra slot and determines each
permutation of local coordinates. Compatibility with the direct
clipping oracle is an equality in the denoted group.
-/

namespace GI.Abelian.Types

variable {I : Type*}

def withEmpty : Equiv.Perm I →* Equiv.Perm (Option I) where
  toFun e := e.optionCongr
  map_one' := by ext x; cases x <;> rfl
  map_mul' a b := by ext x; cases x <;> rfl

theorem withEmpty_none (e : Equiv.Perm I) : withEmpty e none = none := rfl

theorem withEmpty_some (e : Equiv.Perm I) (i : I) : withEmpty e (some i) = some (e i) := rfl

namespace Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable GI.Abelian.Preliminary

variable {F A V : Type} {Q : Type*} [Group Q] [Field F] [Group A]
    [AddCommGroup V] [Module F V] {H : Subgroup A} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F A V) [Finite V]

variable {D : Type} [Group D] {n : ℕ} (C : Cover.Chart D Q (Index ρ H) n)

def slotMap := withEmpty.comp ((p.labels ρ).toPerm.comp C.top)

omit [Finite V] in
theorem slotMap_trivial : C.top.ker ≤ (p.slotMap ρ C).ker := by
  intro g hg
  rw [MonoidHom.mem_ker,slotMap,MonoidHom.comp_apply,MonoidHom.comp_apply,
    MonoidHom.mem_ker.mp hg,map_one,map_one]

variable [DecidableEq (Index ρ H)] {q : D →* p.enlarged ρ}
    (h : C.Valid q (p.top ρ) (p.kernelProduct ρ))

include h in
theorem clip_conjugate (g : D) (x : C.top.ker) (i j : Index ρ H)
    (he : p.slotMap ρ C g (some i) = some j) :
    q (C.clip (Direct.singleton j) (MulAut.conjNormal g x).val) =
      q g * q (C.clip (Direct.singleton i) x.val) * (q g)⁻¹ := by
  have hj : (p.labels ρ).toPerm ((p.top ρ) (q g)) i = j := by
    change (p.labels ρ).toPerm (((p.top ρ).comp q) g) i = j
    rw [← h.top]
    exact Option.some.inj he
  let f := Direct.toKernel q (p.top ρ) C.top h.top
  have hm : f (MulAut.conjNormal g x) = MulAut.conjNormal (q g) (f x) := by
    apply Subtype.ext
    change q (g * x.val * g⁻¹) = q g * q x.val * (q g)⁻¹
    rw [map_mul,map_mul,map_inv]
  rw [Direct.clip_eq _ _ _ _ h.top _ h.clip Direct.singleton j,
    Direct.clip_eq _ _ _ _ h.top _ h.clip Direct.singleton i,← hj]
  change (Direct.mask _ _ _ _ (f _)).val = _
  rw [hm,mask_conjugate _ _ _ _ (p.conjugate_entry ρ (q g))]
  rfl

end Projection

end GI.Abelian.Types
