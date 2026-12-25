module

public import GITheory.Group.Height.Outer.Geck.Diagram.Separation.Basic
public import GITheory.Group.Height.Outer.Geck.Positive.Reversal

@[expose] public section

/-!
# Weyl equivariance of the folded pairing

A Weyl element commuting with the diagram bijects the two summation
orbits. Transporting both arguments leaves each summand unchanged.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ} [Finite ι] [P.IsReduced]

theorem fold_weyl (h : TwistedType b e) (D : Diagram b) {w : P.weylGroup}
    (hw : w ∈ folded D) (i j : ι) :
    fold D (P.weylGroupToPerm w i) (P.weylGroupToPerm w j) = fold D i j := by
  symm
  unfold fold
  apply Finset.sum_bij (fun k _ => P.weylGroupToPerm w k)
  · exact fun k hk => (folded_orbit_iff h D hw j k).mpr hk
  · exact fun _ _ _ _ he => (P.weylGroupToPerm w).injective he
  · intro k hk
    obtain ⟨l,rfl⟩ := (P.weylGroupToPerm w).surjective k
    exact ⟨l,(folded_orbit_iff h D hw j l).mp hk,rfl⟩
  · intro k _
    symm
    exact w.val.toHom.pairing

theorem fold_weyl_inv (h : TwistedType b e) (D : Diagram b) {w : P.weylGroup}
    (hw : w ∈ folded D) (i j : ι) :
    fold D (P.weylGroupToPerm w⁻¹ i) j = fold D i (P.weylGroupToPerm w j) := by
  rw [← fold_weyl h D hw (P.weylGroupToPerm w⁻¹ i) j,← Equiv.Perm.mul_apply,
    ← map_mul,mul_inv_cancel,map_one,Equiv.Perm.one_apply]

end GI.Geck.Bruhat
