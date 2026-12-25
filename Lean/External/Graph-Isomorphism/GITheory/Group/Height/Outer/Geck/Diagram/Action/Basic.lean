module

public import GITheory.Group.Height.Outer.Geck.Diagram.Action.Orbits
public import GITheory.Group.Height.Outer.Geck.Diagram.Blocks
public import GITheory.Group.Height.Outer.Geck.Weyl.TwistWord
public import GITheory.Group.Height.Outer.Geck.Bruhat.Basic

@[expose] public section

/-!
# Weyl permutations on the folded roots

The Weyl permutation of a fixed monomial representative commutes with
the diagram. Descending it to the orbit set gives the signed action
for the fixed matrix group.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] [Finite K]
  (D : Diagram b) (τ : RingAut K)

def fixedPerm : fixedN D τ →* Equiv.Perm ι :=
  (P.weylGroupToPerm.comp (weylHom b K)).comp (Subgroup.inclusion inf_le_left)

theorem fixedPerm_apply (n : fixedN D τ) (i : ι) :
    fixedPerm D τ n i = P.weylGroupToPerm (weylHom b K ⟨n.val,n.property.1⟩) i := rfl

theorem fixedPerm_commute (n : fixedN D τ) (i : ι) :
    fixedPerm D τ n (D.root i) = D.root (fixedPerm D τ n i) := by
  let m : monomial b K := ⟨n.val,n.property.1⟩
  have hm : twistMonomial D τ m = m :=
    Subtype.ext (congrArg (fun x : group b K => x.val)
      ((mem_fixedGroup_iff D τ (monomial_le b K m.property)).mp n.property.2))
  have he := twist_weylPerm D τ m i
  rw [hm] at he
  exact he

def foldedPerm : fixedN D τ →* Equiv.Perm (Orb D) where
  toFun n :=
    { toFun := fun O => orb D (fixedPerm D τ n O.rep)
      invFun := fun O => orb D (fixedPerm D τ n⁻¹ O.rep)
      left_inv := by
        intro O
        dsimp only
        rw [orb_map_rep D (fixedPerm_commute D τ n⁻¹),map_inv,
          ← Equiv.Perm.mul_apply,inv_mul_cancel,Equiv.Perm.one_apply,orb_rep]
      right_inv := by
        intro O
        dsimp only
        rw [orb_map_rep D (fixedPerm_commute D τ n),map_inv,
          ← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,orb_rep] }
  map_one' := by
    ext O : 1
    change orb D (fixedPerm D τ 1 O.rep) = O
    rw [map_one,Equiv.Perm.one_apply,orb_rep]
  map_mul' n m := by
    ext O : 1
    change orb D (fixedPerm D τ (n*m) O.rep) =
      orb D (fixedPerm D τ n (orb D (fixedPerm D τ m O.rep)).rep)
    rw [orb_map_rep D (fixedPerm_commute D τ n),map_mul,Equiv.Perm.mul_apply]

def foldedDatum : Datum (Rep b K) (Orb D) where
  pos O := b.IsPos O.rep
  neg O := orb D (P.reflectionPerm O.rep O.rep)
  simple := ∅
  X := fixedBlock D τ
  N := fixedN D τ
  H := fixedH D τ
  σ := foldedPerm D τ
  rep i := False.elim i.property

theorem folded_σ_orb (n : fixedN D τ) (i : ι) :
    (foldedDatum D τ).σ n (orb D i) = orb D (fixedPerm D τ n i) :=
  orb_map_rep D (fixedPerm_commute D τ n) i

theorem folded_pos_orb (i : ι) : (foldedDatum D τ).pos (orb D i) ↔ b.IsPos i :=
  orb_pos_rep D i

theorem folded_neg_orb (i : ι) :
    (foldedDatum D τ).neg (orb D i) = orb D (P.reflectionPerm i i) :=
  orb_neg_rep D i

end GI.Geck.Bruhat
end
