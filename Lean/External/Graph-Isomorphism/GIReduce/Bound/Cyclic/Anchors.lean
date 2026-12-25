module

public import GIReduce.Bound.Cyclic.Fiber

@[expose] public section

/-!
# Two local anchors suffice for an affine position

Pair membership is tested on two copies of the original cover domain.
The remaining points are q copies of a square of a cyclic fiber. In a
fiber the distinguished pair consists of the identity and a generator.
An element of the affine group fixes this pair just when it acts
trivially throughout that fiber.
-/

namespace GI.Faithful.TopQuestion

open GI.Position GI.Position.Batches GI.Position.WreathAction

variable {d : ℕ} (t : TopQuestion d) (j : ℕ)

abbrev PairPoints := Fin t.points ⊕ Fin t.points

def pairPerm : t.matching →* Equiv.Perm t.PairPoints :=
  ((Equiv.Perm.sumCongrHom _ _).comp (t.faithful.prodMap t.faithful)).comp t.matching.subtype

theorem pairPerm_injective : Function.Injective t.pairPerm :=
  (Equiv.Perm.sumCongrHom_injective.comp
    (t.faithful_injective.prodMap t.faithful_injective)).comp t.matching.subtype_injective

def pairPoints : List t.PairPoints :=
  (List.finRange _).map Sum.inl ++ (List.finRange _).map Sum.inr

theorem pair_points_complete (x : t.PairPoints) : x ∈ t.pairPoints := by
  cases x with
  | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))

abbrev FiberPoints := Fin t.q × (t.J.visible j × t.J.visible j)

def fiberAction : RightAction t.matching (t.FiberPoints j) :=
  let a := RightAction.ofPerm (MonoidHom.id (Equiv.Perm (t.J.visible j)))
  (Wreath.action _ (a.prod a)).comap (t.affineTarget j)

def mark (i : Fin t.q) : t.FiberPoints j := (i,1,t.J.distinguished j)

theorem exact_mark (hj : 0 < j) (i : Fin t.q) :
    (slots (t.affineTarget j)).idle i = (t.fiberAction j).stabilizer (t.mark j i) := by
  ext z
  change z ∈ idle (t.affineTarget j) i ↔ _
  rw [idle_iff,t.affine_anchor j z hj i,RightAction.mem_stabilizer]
  let g := t.affineTarget j z
  change g.outer i = i ∧ g.base i 1 = 1 ∧ g.base i _ = _ ↔
    (g.outer⁻¹ i, (g.base i)⁻¹ 1, (g.base i)⁻¹ (t.J.distinguished j)) =
      (i,1,t.J.distinguished j)
  simp only [Prod.mk.injEq,Equiv.Perm.inv_eq_iff_eq]
  exact and_congr eq_comm (and_congr eq_comm eq_comm)

abbrev AffineSpace := t.PairPoints ⊕ t.FiberPoints j

def affineDomain (hj : 0 < j) : Domain (t.affineTarget j) (t.AffineSpace j) where
  action := (RightAction.ofPerm t.pairPerm).sum (t.fiberAction j)
  injective := by
    intro g h he
    apply t.pairPerm_injective
    apply inv_inj.mp
    apply Equiv.ext
    intro x
    have hu := congrArg (fun p : Equiv.Perm (t.AffineSpace j) => p⁻¹ (.inl x)) he
    rw [RightAction.inv_toPerm_apply,RightAction.inv_toPerm_apply] at hu
    exact Sum.inl.inj hu
  anchor i := .inr (t.mark j i)
  exact i := by
    rw [t.exact_mark j hj i]
    ext z
    rw [RightAction.mem_stabilizer,RightAction.mem_stabilizer,RightAction.sum_inr,Sum.inr.injEq]
  points := t.pairPoints.map Sum.inl ++
    (List.finRange t.q ×ˢ (t.J.visibleList j ×ˢ t.J.visibleList j)).map Sum.inr
  complete := by
    rintro (x|⟨i,a,b⟩)
    · exact List.mem_append_left _ (List.mem_map_of_mem (t.pair_points_complete x))
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_product.mpr
      ⟨List.mem_finRange _,List.mem_product.mpr
        ⟨t.J.visible_complete j hj a,t.J.visible_complete j hj b⟩⟩))

theorem affineDomain_length (hj : 0 < j) :
    (t.affineDomain j hj).points.length ≤
      t.points + t.points + t.q * (j*j) := by
  simp only [affineDomain,pairPoints,List.length_append,List.length_map,
    List.length_product,List.length_finRange]
  have h := t.J.visible_length j hj
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)) _

end GI.Faithful.TopQuestion
