module

public import GITheory.LogSquared.Models.InnerAction
public import GITheory.LogSquared.Classical.Covectors

@[expose] public section

/-!
# Transport of projective actions back to the original automorphism group
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open _root_.CFSG.Open GI.Simple.ClassicalBridge
variable {E K X : Type} [Field E] [Field K] [Algebra E K]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} {Q : ProjectiveRight E J X}

variable {H : Type} [Group H] (e : H ≃* T)

abbrev renamed (e : H ≃* T) (J : Subgroup (MulAut T)) :=
  J.comap (MulAut.congr e).toMonoidHom

def forgetName (J : Subgroup (MulAut T)) : renamed e J →* J :=
  ((MulAut.congr e).toMonoidHom.comp (renamed e J).subtype).codRestrict J
    (fun x => x.property)

theorem forgetName_bijective (J : Subgroup (MulAut T)) :
    Function.Bijective (forgetName e J) := by
  constructor
  · intro a b he
    exact Subtype.ext ((MulAut.congr e).injective (congrArg Subtype.val he))
  intro j
  obtain ⟨a,ha⟩ := (MulAut.congr e).surjective j.val
  exact ⟨⟨a,show MulAut.congr e a ∈ J from ha.symm ▸ j.property⟩,Subtype.ext ha⟩

theorem rename_conj (x : H) : MulAut.congr e (MulAut.conj x) = MulAut.conj (e x) := by
  ext y
  simp [MulAut.congr_apply,MulAut.conj_apply]

theorem rename_inner (hJ : GI.Simple.inner T ≤ J) :
    GI.Simple.inner H ≤ renamed e J := by
  rintro _ ⟨x,rfl⟩
  change MulAut.congr e (MulAut.conj x) ∈ J
  rw [rename_conj]
  exact hJ ⟨e x,rfl⟩

omit [FiniteDimensional E X] in
theorem absolute_rename (hJ : GI.Simple.inner T ≤ J) (hi : Absolute K Q (innerAction hJ)) :
    Absolute K (Q.comap (forgetName e J)) (innerAction (rename_inner e hJ)) := by
  intro S hn hs
  apply hi S hn
  intro t
  obtain ⟨x,rfl⟩ := e.surjective t
  have he : innerAction hJ (e x) =
      forgetName e J (innerAction (rename_inner e hJ) x) :=
    Subtype.ext (rename_conj e x).symm
  simp only [he]
  exact hs x

omit [FiniteDimensional E X] in
theorem original_lines {s : List (Fourth E (Dual E X))}
    (h : FourthLines (Q.comap (forgetName e J)) s) : FourthLines Q s := by
  refine ⟨h.size,h.nonzero,h.distinct,h.spans,?_⟩
  intro L hL j
  obtain ⟨i,rfl⟩ := (forgetName_bijective e J).2 j
  exact h.invariant L hL i

end GI.LogSquared.Models

