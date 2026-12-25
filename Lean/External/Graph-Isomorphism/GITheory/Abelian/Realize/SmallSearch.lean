module

public import GITheory.Abelian.Realize.Calibration
public import GITheory.Abelian.Realize.ChainElements
public import GITheory.Abelian.Realize.PairTest

@[expose] public section

/-!
# Finite recognition in degrees seven and eight

First check the group order by sifting. Only when it matches do we
read the transversal products. Fix the first element of order seven, then try
elements of order three as the second generator. The graph test
certifies a chart even when the order alone does not identify the
group.
-/

namespace GI.Abelian.Realize.SmallAlt

open GI.Service GI.Tables.Label.Decode

def natural (v : ℕ) : Domain (Alt v) (Fin v) where
  ρ := RightAction.ofPerm (Alt v).subtype
  faithful := by
    rw [RightAction.toPerm_ofPerm]
    exact (Alt v).subtype_injective
  points := List.finRange v
  covers := List.mem_finRange
  nodup := List.nodup_finRange v

variable {G X : Type} [Group G] [Finite G] [DecidableEq G]
    [Fintype X] [DecidableEq X] {v : ℕ}
    (c : Plan v) (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

def sevenTest (x : G) := decide (x ^ 7 = 1 ∧ x ≠ 1)

omit [Finite G] in
theorem seven_spec (x : G) : sevenTest x ↔ orderOf x = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [sevenTest,decide_eq_true_eq,orderOf_eq_prime_iff]

def Plan.trial (x y : G) :=
  decide (y ^ 3 = 1 ∧ y ≠ 1) && PairTest.test D (natural v) (v.factorial / 2) c.a c.b x y

omit [Finite G] in
theorem Plan.trial_spec (x y : G) : c.trial D x y ↔
    orderOf y = 3 ∧ PairTest.test D (natural v) (v.factorial / 2) c.a c.b x y := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [trial,Bool.and_eq_true,decide_eq_true_eq,orderOf_eq_prime_iff]

include hs in
omit [DecidableEq G] [Finite G] in
theorem size : D.order s = Nat.card G := by
  rw [D.order_eq,hs,Subgroup.card_top]

namespace Plan

def search (hs : listGroup s = ⊤) : Option (G ≃* Alt v) :=
  let t := ChainElements.chain D s
  if h : Sift.order t = v.factorial / 2 then
    let l := ChainElements.read t
    match l.find? sevenTest with
    | none => none
    | some x =>
      match hy : l.find? (c.trial D x) with
      | none => none
      | some y =>
        let hp := PairTest.sound ((size D s hs).symm.trans h) c.card c.top
          ((c.trial_spec D x y).mp (List.find?_some hy)).2
        some (PairTest.recover D (natural v) _ hp)
  else none

include c in
omit [DecidableEq G] [Finite G] in
theorem length (h : D.order s = v.factorial / 2) :
    (ChainElements.read (ChainElements.chain D s)).length ≤ 20160 :=
  ((ChainElements.count D s).trans h).le.trans c.limit

include c in
omit [DecidableEq G] in
theorem products (h : D.order s = v.factorial / 2) :
    ChainElements.products (ChainElements.chain D s) ≤ Fintype.card X * 20160 :=
  (ChainElements.work D s).trans (Nat.mul_le_mul_left _ (h.le.trans c.limit))

theorem complete (e : G ≃* Alt v) : c.search D s hs ≠ none := by
  have h : Sift.order (ChainElements.chain D s) = v.factorial / 2 :=
    (size D s hs).trans ((Nat.card_congr e.toEquiv).trans c.card)
  have hm (g : G) := ChainElements.complete (ChainElements.certified D s) (hs.ge (Subgroup.mem_top g))
  rw [search]
  dsimp only
  rw [dite_eq_left h]
  split
  · rename_i hx
    exact (List.find?_eq_none.mp hx _ (hm (e.symm c.a))
      ((seven_spec _).mpr ((e.symm.orderOf_eq _).trans c.long))).elim
  rename_i x hx
  obtain ⟨f,hf⟩ := c.normalize e ((seven_spec x).mp (List.find?_some hx))
  split
  · rename_i hy
    have ha : c.trial D x (f.symm c.b) := (c.trial_spec _ _ _).mpr
      ⟨(f.symm.orderOf_eq _).trans c.short,
        PairTest.accepts f c.card c.top hf (f.apply_symm_apply _)⟩
    exact (List.find?_eq_none.mp hy _ (hm _) ha).elim
  exact Option.some_ne_none _

theorem none_iff : c.search D s hs = none ↔ ¬ Nonempty (G ≃* Alt v) := by
  refine ⟨fun h ⟨e⟩ => c.complete D s hs e h,fun h => ?_⟩
  cases c.search D s hs with
  | none => rfl
  | some e => exact (h ⟨e⟩).elim

include c in
omit [DecidableEq G] [Finite G] in
theorem sift_length (x y : G) :
    (Sift.strongList (Paired.action D.ρ (natural v).ρ)
      ((natural v).points.map Sum.inr ++ D.points.map Sum.inl) [(x,c.a),(y,c.b)]).length
      ≤ 2 + (Fintype.card X + 8)^2 := by
  apply (PairTest.strong_length D (natural v) _).trans
  rw [List.length_cons,List.length_cons,List.length_nil,Fintype.card_fin,pow_two]
  have := c.upper
  exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _

end Plan
end GI.Abelian.Realize.SmallAlt
