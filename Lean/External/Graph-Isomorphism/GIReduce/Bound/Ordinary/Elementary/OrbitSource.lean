module

public import GIReduce.Bound.Ordinary.Elementary.Origin

@[expose] public section

/-!
# The transitive domains of a lifted subgroup

Every point names its full orbit under the group of conjugating
pairs. Repeated names cause no problem. Killing all these orbits
forces the original permutation to be the identity.
-/

namespace GI.Vector.Source.Origin

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {H D V X : Type} [Group H] [Group D]
    [AddCommGroup V] [Module (ZMod p) V] {ρ : LinearRight (ZMod p) D V}
    (S : Origin H ρ) (π : H →* Equiv.Perm X)

def action : S.carrier →* Equiv.Perm X := π.comp S.source

def orbit (x : X) : Set X := Set.range fun g => S.action π g x

instance inhabitedOrbit (x : X) : Nonempty ↥(S.orbit π x) :=
  ⟨⟨x,1,by simp⟩⟩

theorem stays (x : X) (g : S.carrier) (y : S.orbit π x) :
    S.action π g y.val ∈ S.orbit π x := by
  obtain ⟨_,h,rfl⟩ := y
  exact ⟨g*h,by simp⟩

def atPoint (x : X) : S.carrier →* Equiv.Perm ↥(S.orbit π x) where
  toFun g :=
    { toFun y := ⟨S.action π g y.val,S.stays π x g y⟩
      invFun y := ⟨S.action π g⁻¹ y.val,S.stays π x g⁻¹ y⟩
      left_inv y := Subtype.ext (by
        change S.action π g⁻¹ (S.action π g y.val) = _
        rw [map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply])
      right_inv y := Subtype.ext (by
        change S.action π g (S.action π g⁻¹ y.val) = _
        rw [map_inv,Equiv.Perm.inv_def,Equiv.apply_symm_apply]) }
  map_one' := Equiv.ext fun y => Subtype.ext (by
    change S.action π 1 y.val = _
    rw [map_one]; rfl)
  map_mul' g h := Equiv.ext fun y => Subtype.ext (by
    change S.action π (g*h) y.val = _
    rw [map_mul]; rfl)

theorem transitive (x : X) (y z : S.orbit π x) : ∃ g, S.atPoint π x g y = z := by
  obtain ⟨_,g,rfl⟩ := y
  obtain ⟨_,h,rfl⟩ := z
  refine ⟨h*g⁻¹,Subtype.ext ?_⟩
  change S.action π (h*g⁻¹) (S.action π g x) = S.action π h x
  rw [map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.symm_apply_apply]

theorem fixes (x : X) {g : S.carrier} (h : g ∈ (S.atPoint π x).ker) :
    S.action π g x = x := by
  let y : S.orbit π x := ⟨x,1,by simp⟩
  exact congrArg Subtype.val (congrArg (fun a : Equiv.Perm ↥(S.orbit π x) => a y)
    (MonoidHom.mem_ker.mp h))

theorem inner_conj (g : S.carrier) (u v : S.A)
    (he : v.val = (S.source g)⁻¹ * u.val * S.source g) :
    S.inner v = g⁻¹ * S.inner u * g := by
  apply Subtype.ext
  apply Prod.ext
  · exact he
  · change (1 : D) = g.val.2⁻¹ * 1 * g.val.2
    rw [mul_one,inv_mul_cancel]

end GI.Vector.Source.Origin
