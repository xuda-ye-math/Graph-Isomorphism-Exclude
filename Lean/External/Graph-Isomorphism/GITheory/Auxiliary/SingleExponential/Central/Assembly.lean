module

public import GITheory.Auxiliary.SingleExponential.Central.Positions

@[expose] public section

/-!
# Assembly on displayed generators of a split layer

It suffices to give compatible images on the cubic generators in each
factor and on the complement. These data determine the full map,
including its exact values on the displayed generators.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Layer

variable {A : Type} [Group A] (L : Layer A)

open Subgroup

variable {Y : Type} [Group Y]

abbrev Points := Point L.a L.b
abbrev generator (i : L.I) (j : L.Points) := L.embed i (cycle L.distinct j)

theorem agree_power {r s : L.N →* Y}
    (h : ∀ i j, r (L.slot i (cycle L.distinct j)) = s (L.slot i (cycle L.distinct j))) :
    r = s := by
  have he : r.comp L.e.symm.toMonoidHom = s.comp L.e.symm.toMonoidHom := by
    apply MonoidHom.pi_ext
    intro i x
    exact DFunLike.congr_fun
      (hom_ext L.distinct (f := r.comp (L.slot i)) (g := s.comp (L.slot i)) (h i)) x
  apply MonoidHom.ext
  intro n
  obtain ⟨x,rfl⟩ := L.e.symm.surjective n
  exact DFunLike.congr_fun he x

theorem agree {r s : A →* Y}
    (hs : ∀ i j, r (L.generator i j) = s (L.generator i j))
    (hk : ∀ k : L.K, r k.val = s k.val) : r = s := by
  have he : r.comp L.N.subtype = s.comp L.N.subtype := L.agree_power hs
  apply MonoidHom.ext
  intro a
  obtain ⟨⟨n,k⟩,rfl⟩ := L.complement.surjective a
  change r (n.val*k.val) = s (n.val*k.val)
  rw [map_mul,map_mul,hk]
  exact congrArg (· * s k.val) (DFunLike.congr_fun he n)

theorem assemble (s : L.I → L.T →* Y) (t : L.K →* Y)
    (comm : Pairwise fun i j => ∀ x y, Commute (s i x) (s j y))
    (equiv : ∀ k i j, MulAut.conj (t k) (s i (cycle L.distinct j)) =
      s (L.positions k i) (L.mode k i (cycle L.distinct j))) :
    ∃ r : A →* Y, (∀ i j, r (L.generator i j) = s i (cycle L.distinct j)) ∧
      ∀ k : L.K, r k.val = t k := by
  let u := (MonoidHom.noncommPiCoprod s comm).comp L.e.toMonoidHom
  have hu (i x) : u (L.slot i x) = s i x := by
    change MonoidHom.noncommPiCoprod s comm (L.e (L.e.symm
      (Pi.mulSingle (M := fun _ => L.T) i x))) = _
    rw [MulEquiv.apply_symm_apply,MonoidHom.noncommPiCoprod_mulSingle]
  let φ := L.N.normalizerMonoidHom.comp (inclusion
    (show L.K ≤ normalizer L.N from L.N.normalizer_eq_top ▸ le_top))
  have e (k : L.K) : u.comp (φ k).toMonoidHom = (MulAut.conj (t k)).toMonoidHom.comp u := by
    apply L.agree_power
    intro i j
    change u (MulAut.conjNormal k.val (L.slot i (cycle L.distinct j))) =
      MulAut.conj (t k) (u (L.slot i (cycle L.distinct j)))
    rw [L.moves,hu,hu,equiv]
  let d := SemidirectProduct.mulEquivSubgroup L.complement
  let v := SemidirectProduct.lift u t e
  have h (n : L.N) (k : L.K) : v (d.symm (n.val*k.val)) = u n*t k := by
    change v (d.symm (d ⟨n,k⟩)) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  refine ⟨v.comp d.symm.toMonoidHom,fun i j => ?_,fun k => ?_⟩
  · have he := h (L.slot i (cycle L.distinct j)) 1
    rw [hu,Subgroup.coe_one,mul_one,map_one,mul_one] at he
    exact he
  · have he := h 1 k
    rw [Subgroup.coe_one,one_mul,map_one,one_mul] at he
    exact he

end GI.Auxiliary.SingleExponential.Central.Layer
