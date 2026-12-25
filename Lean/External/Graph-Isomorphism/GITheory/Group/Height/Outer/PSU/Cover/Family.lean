module

public import GITheory.Group.Height.Outer.PSU.Cover.Projective
public import GITheory.Group.Height.Outer.PSU.Base.RankOne
public import GITheory.Group.Unitary.Projective
public import GITheory.Group.LinearRoot.Outer

@[expose] public section

/-!
# Passing from the classified unitary family to a hyperbolic cover

A nontrivial projective unitary group has matrix dimension at least two.
The plane is projective linear over the fixed field. In larger dimensions
the hyperbolic chart has a nonempty middle block and gives a cover with
kernel exactly the center. Such a cover also recovers the standard model.
-/

namespace GI.Simple

open Matrix GI.Height.OuterBudget.Unitary

universe u v

variable {T : Type u} [Group T]

theorem ProjectiveUnitary.linear_or_cover [Nontrivial T] (h : ProjectiveUnitary.{u,v} T) :
    ProjectiveLinear.{u,v} T ∨
    ∃ (n : ℕ) (F : Type v) (_ : Field F) (_ : StarRing F) (_ : Finite F)
      (q : SU (Fin (n+1)) F →* T), (∃ z : F, star z ≠ z) ∧ Function.Surjective q ∧
        q.ker = Subgroup.center (SU (Fin (n+1)) F) := by
  obtain ⟨n,F,_,_,_,⟨z,hz⟩,⟨e⟩⟩ := h
  have hn : 2 ≤ n := by
    let p := QuotientGroup.mk' (Subgroup.center (specialUnitaryGroup (Fin n) F))
    simpa only [Nat.card_fin] using Hermitian.two_le (e.toMonoidHom.comp p)
      (e.surjective.comp (QuotientGroup.mk'_surjective _))
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  cases m with
  | zero =>
    exact Or.inl ⟨0,Hermitian.fixed F,inferInstance,inferInstance,⟨(rankOneProjective hz).trans e⟩⟩
  | succ m =>
    obtain ⟨q,hq,hk⟩ := cover_exact (n := m) hz e
    exact Or.inr ⟨m,F,inferInstance,inferInstance,inferInstance,q,⟨z,hz⟩,hq,hk⟩

theorem ProjectiveUnitary.of_cover {n : ℕ} {F : Type v} [Field F] [StarRing F] [Finite F]
    {z : F} (hz : star z ≠ z) (q : SU (Fin (n+1)) F →* T) (hq : Function.Surjective q)
    (hk : q.ker = Subgroup.center (SU (Fin (n+1)) F)) : ProjectiveUnitary.{u,v} T := by
  obtain ⟨a⟩ := exists_chartEquiv hz n
  let t := QuotientGroup.congr _ _ a.symm ((Subgroup.map_center_eq a.symm).trans hk.symm)
  exact ⟨n+3,F,inferInstance,inferInstance,inferInstance,⟨z,hz⟩,
    ⟨t.trans (QuotientGroup.quotientKerEquivOfSurjective q hq)⟩⟩

end GI.Simple
