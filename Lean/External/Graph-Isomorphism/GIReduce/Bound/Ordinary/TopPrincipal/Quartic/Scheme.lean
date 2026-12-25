module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.FromSystem

@[expose] public section

/-!
# All moving positions, with the fixed fourth powers split into lines

Each moving position contributes exactly one quotient, the identity
on its complete fourth power. The other positions contribute the
coordinates of their line bases. The joint map is an isomorphism.
-/

noncomputable section

namespace GI.Vector.Coordinates.Join.Quartic

open GI.FiniteAlgebra Module GI.Vector.Affine.Frame
open scoped TensorProduct DirectSum

variable {F G U X J : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}
    (S : Decompose.System ρ (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))

def parts : ∀ k, Pieces F (FourthPower.Space F (V k))
  | .inl _ => identityPieces _ _
  | .inr j => (L j).pieces

abbrev Label := Pieces.Label (parts S L)

def act (a : Label S L) (g : G) : Label S L
  | .inl _ => ()
  | .inr j => (L j).labels.act (a (.inr j)) g

def labels : RightAction G (Label S L) where
  act := act S L
  act_one a := by
    funext k
    cases k with
    | inl _ => rfl
    | inr j => exact (L j).labels.act_one (a (.inr j))
  act_mul a g h := by
    funext k
    cases k with
    | inl _ => rfl
    | inr j => exact (L j).labels.act_mul (a (.inr j)) g h

theorem packet_onto (k : X ⊕ J) : Function.Surjective (parts S L k).packet := by
  cases k with
  | inl i =>
    intro w
    refine ⟨w (),?_⟩
    ext a
    erw [Pieces.packet_apply]
  | inr j =>
    intro w
    refine ⟨(L j).b.equivFun.symm (fun i => w i),?_⟩
    ext i
    rw [Pieces.packet_apply]
    exact congrFun ((L j).b.equivFun.apply_symm_apply (fun t => w t)) i

variable [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]

abbrev base := decomposition V (moving S) (line S) ρ (realization S)

abbrev scheme : (base S).fourth.Scheme where
  pieces := parts S L
  labels := labels S L
  carry := by
    intro a g k
    change X ⊕ J at k
    cases k with
    | inl i =>
      intro v hv
      change v = 0 at hv
      change S.motion.fourth.lift g (.inl i) v = 0
      rw [hv]
      exact map_zero (S.motion.fourth.lift g (.inl i))
    | inr j => exact (L j).carry (a (.inr j)) g

/-- The projections together realize the entire fourth power, including
sums of pure tensors. -/
def coordinates : FourthPower.Space F U ≃ₗ[F] ⨁ a : Label S L, Pieces.Output (parts S L) a :=
  let T := PiTensorProduct.map (fun k => (parts S L k).packet)
  let h : Function.Bijective T :=
    ⟨map_injective _ (fun k => (parts S L k).packet_injective),
     map_surjective _ (packet_onto S L)⟩
  (base S).fourth.e.trans
    ((LinearEquiv.ofBijective T h).trans PiTensorProduct.ofDirectSumEquiv)

theorem coordinates_apply (v : FourthPower.Space F U) (a : Label S L) :
    coordinates S L v a = (scheme S L).projection a v :=
  Pieces.combined_apply (parts S L) _ a

include S in
omit [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J] [Module.Finite F U] in
theorem slot_positive (i : X ⊕ J) : 0 < finrank F (V i) := by
  have : Nontrivial (V i) := by
    by_contra! h
    have he : (1 : End F (V i)) = 0 := LinearMap.ext fun _ => h.elim _ _
    have hx := congrArg (S.f i) he
    rw [map_one,map_zero] at hx
    exact one_ne_zero hx
  exact Module.finrank_pos

theorem count : Fintype.card (scheme S L).family.I ≤ finrank F U ^ 4 := by
  have h := (scheme S L).count 1 (by
    intro k
    rw [pow_one]
    change X ⊕ J at k
    cases k with
    | inl i =>
      change Fintype.card Unit ≤ finrank F (FourthPower.Space F (V (.inl i)))
      rw [Fintype.card_unit,FourthPower.dimension]
      exact Nat.one_le_pow _ _ (slot_positive S _)
    | inr j => exact (L j).count.le)
  rwa [pow_one,FourthPower.dimension] at h

theorem ordered : Fintype.card ((scheme S L).family.I × (scheme S L).family.I) ≤
    finrank F U ^ 8 := by
  rw [Fintype.card_prod,show 8 = 4 + 4 from rfl,pow_add]
  exact Nat.mul_le_mul (count S L) (count S L)

include S in
theorem positions (hm : ∀ i : X, 2 ≤ finrank F (V (.inl i))) :
    2 ^ Fintype.card X ≤ finrank F U := by
  rw [S.dimensions,Fintype.prod_sum_type]
  have h : ∏ _ : X, 2 ≤ ∏ i : X, finrank F (V (.inl i)) :=
    Finset.prod_le_prod fun i _ => hm i
  rw [Finset.prod_const,Finset.card_univ] at h
  exact h.trans (Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun j _ => slot_positive S (.inr j)))

end GI.Vector.Coordinates.Join.Quartic
