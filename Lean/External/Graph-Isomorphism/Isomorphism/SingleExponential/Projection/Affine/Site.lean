module

public import Isomorphism.SingleExponential.Projection.Affine.Prepare
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Site
public import GIMachine.Quartic.Affine.Descent.Problem

@[expose] public section

/-!
# Initializing descent on the two copies of the source

The bounded frame acts on a disjoint sum. Its numbering on the
concatenation of both canonical point lists is the original paired
permutation representation, including on the homogeneous subgroup.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine

open GI.Faithful GI.Faithful.Layer GI.Vector.Affine
open GI.FiniteAlgebra.Transport (asMembers)
open GI.RAM.First.Quartic.Inflation.Affine (moduleFrame job)
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Call

attribute [local instance] Call.v

variable (z : Call)

abbrev M := moduleFrame z.t z.B z.U z.hb (v := z.v) z.e

abbrev u : z.M.G →* Perm (z.t.points + z.t.points) := GI.RAM.First.Quartic.Inflation.Affine.numbered z.t z.a

abbrev x : GI.Vector.Affine.Job z.M := job z.t z.B z.U z.hb (v := z.v) z.e

theorem numbered_eq :
    finSumFinEquiv.permCongrHom.toMonoidHom.comp z.M.π.toPerm = z.u := by
  have h : z.t.pairDomain.ρ.toPerm =
      (Equiv.Perm.sumCongrHom _ _).comp (z.t.faithful.prodMap z.t.faithful) :=
    RightAction.toPerm_ofPerm _
  change finSumFinEquiv.permCongrHom.toMonoidHom.comp
    (z.t.pairDomain.ρ.toPerm.comp (listGroup z.a.generators).subtype) = _
  rw [h]
  rfl

def view : View z.M z.u where
  e := finSumFinEquiv
  points := GI.RAM.First.Quartic.Inflation.Solvable.pair_order _
  action := by
    intro g y
    rw [← z.numbered_eq]
    change finSumFinEquiv (z.M.π.toPerm g y) =
      finSumFinEquiv (z.M.π.toPerm g (finSumFinEquiv.symm (finSumFinEquiv y)))
    rw [Equiv.symm_apply_apply]

end Call

structure Valid (i : ℕ) extends Call where
  hd : 5 ≤ d
  h : SmallIndex i N t
  he : t.J.cyclicLifts = []
  hl : 2^a.generators.length ≤ Nat.card (t.Source × t.Source)

namespace Valid

attribute [local instance] Call.v

variable {i : ℕ} (z : Valid i)

theorem fits : Inflated.AffineInput z.M i z.N := by
  have hn : z.t.affineInput ≤ z.N^6 := Nat.pow_le_pow_left z.h.1 _
  refine ⟨z.t.min_measure.trans z.h.1,z.B.characteristic_parameter z.U z.hb,?_,?_,?_,?_,?_⟩
  · exact Slice.section_order z.t z.B z.U z.hb z.h z.he
  · rw [pair_card]
    exact z.t.affineInput_card.trans hn
  · have hs := z.B.chart_size z.U
    exact (max_le (hs.1.trans z.t.affineInput_square)
      (hs.2.trans z.t.affineInput_square)).trans hn
  · rw [z.view.length]
    exact z.t.affineInput_card.trans hn
  · change (asMembers _ z.a.generators rfl).length ≤ _
    simp only [asMembers,List.length_map,List.length_attach]
    exact (short_pair z.t.pairDomain z.hl).trans (z.t.affineInput_pair.trans hn)

def problem : Problem i where
  d := z.d
  hd := z.hd
  N := z.N
  p := z.B.characteristic z.U
  prime := ⟨z.v.prime⟩
  P := Layer.Pair z.t.points
  M := z.M
  m := z.t.points + z.t.points
  u := z.u
  view := z.view
  x := z.x
  h := Frame.Envelope.initial z.fits

end Valid
end GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine
