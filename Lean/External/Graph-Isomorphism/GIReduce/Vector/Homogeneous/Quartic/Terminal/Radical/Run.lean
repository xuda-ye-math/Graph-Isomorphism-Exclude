module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Locate
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.State
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Visibility

@[expose] public section

/-!
# The full preimage of the solvable radical

A call either enlarges the lower group or shrinks the upper one.
Only visible perfect factors are centralized. The computation uses
no lift of an unknown quotient generator, and the initial generators
of the ambient group can have an unrestricted invisible kernel.
-/

namespace GI.Vector.Homogeneous.Terminal.Radical

open GI.Service GI.ChiefStep GI.Vector.Affine.Search Subgroup

variable {G L X : Type} [Group G] [Group L] [Fintype X] [DecidableEq X] [DecidableEq G]
    {d : ℕ} (D : Domain G X) (π : G →* L) (hπ : Function.Surjective π) (hg : GammaHat d L)
    (s : List G) (hs : listGroup s = ⊤) (test : G → Bool) (ht : ∀ g, test g ↔ π g = 1)

namespace State

variable (z : State π (Fintype.card X))

def advance (h : z.base.group < z.current.group) :
    {w : State π (Fintype.card X) // w.weight < z.weight} := by
  let _ := Finite.of_injective _ D.faithful
  let _ := Finite.of_surjective _ hπ
  let a := locate D z.base z.current h
  let U := z.base.grow D s hs a.val
  have hu : U.group ≤ z.current.group := z.base.grow_le D s hs _ h.le a.property.1
  have ha := a.property.2
  have hl := z.base.strict D s hs a.val ha
  let _ := Radical.soluble D π test ht U
  if hv : Group.IsSolvable (U.group.map π) then
    exact ⟨reset D s hs U hv,z.reset_lt D s hs U hv hl⟩
  else
    have hc := (z.base.dichotomy D s hs a.val ha).resolve_left
      (nonsolvable D π z.soluble hv)
    have hb := visible π z.soluble hv hc.2 (hg.subgroup π.range)
    let V := shrink D s hs z.base z.current a.val ha hc.1 hb
    have hm : V.group < z.current.group := by
      apply lt_of_le_not_ge inf_le_left
      intro he
      have := z.base.section_nontrivial U hl
      have := hc.1
      apply Group.IsPerfect.not_isMulCommutative (sectionGroup z.base.group U.group)
      exact le_centralizer_iff_isMulCommutative.mp
        (map_le_iff_le_comap.mpr (hu.trans (he.trans inf_le_right)))
    let w : State π (Fintype.card X) := {
      base := z.base
      soluble := z.soluble
      current := V
      holds := fun M hM hm => le_inf (z.holds M hM hm)
        (retained π z.soluble hv hc.2 hπ M hM hm) }
    exact ⟨w,Nat.add_lt_add_left (rank_lt (B := V) (U := z.current) hm) _⟩

def finish : (k : ℕ) → (z : State π (Fintype.card X)) → z.weight < k →
    Done π (Fintype.card X)
  | 0,_,h => False.elim (Nat.not_lt_zero _ h)
  | k+1,z,h =>
    let _ := z.current.included D z.base
    if he : z.current.group ≤ z.base.group then z.close he
    else
      let w := z.advance D π hπ hg s hs test ht (lt_of_le_not_ge z.above he)
      finish k w.val (lt_of_lt_of_le w.property (Nat.le_of_lt_succ h))

end State

def compute : Done π (Fintype.card X) :=
  let z := State.start D s hs π
  State.finish D π hπ hg s hs test ht ((Fintype.card X ^ 2 + 1) ^ 2) z (z.length D)

end GI.Vector.Homogeneous.Terminal.Radical
