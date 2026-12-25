module

public import GIReduce.Bound.Ordinary.Matching.Representation
public import GIReduce.Bound.Small.Cut

@[expose] public section

/-!
# The order test for a projected matching step

The sift runs on the generators of the actual projection, even
when a service returns an invalid coset. For valid cosets we can
establish the test ahead of time using a larger subgroup.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Service GI.Bound GI.Tables

variable {d m s n : ℕ} {G : Type} [Group G] (x : Problem d m s n G)
    {j : Internal d} (F : Frame j) (hd : 5 ≤ d) (c : Rules)

def Problem.domain : Domain x.Q (Fin s) where
  ρ := RightAction.ofPerm x.numbered.action
  faithful := by rw [RightAction.toPerm_ofPerm]; exact x.numbered.injective
  points := List.finRange s
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def Problem.order := Nat.clog 2 (x.domain.order x.numbered.gens)

theorem Problem.order_eq : x.order = Nat.clog 2 (Nat.card x.Q) := by
  rw [order,Domain.order_eq,x.numbered.generated,Subgroup.card_top]

def Affordable (k : ℕ) : Prop :=
  k ≤ (F.topCount hd + F.meanCount hd + 1) *
    c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ∧
  (F.topCount hd = 0 → k ≤ (d+2+Nat.clog 2 j.measure)^c.index)

instance (k : ℕ) : Decidable (Affordable F hd c k) := by
  unfold Affordable
  infer_instance

theorem Affordable.mono {l k : ℕ} (h : Affordable F hd c k) (hl : l ≤ k) :
    Affordable F hd c l := ⟨hl.trans h.1,fun h₀ => hl.trans (h.2 h₀)⟩

theorem affordable_of_slots {k : ℕ} (h : k ≤ F.topLog) : Affordable F hd c k := by
  rw [Affordable,F.topCount_eq]
  refine ⟨?_,fun he => (h.trans he.le).trans (Nat.zero_le _)⟩
  apply le_trans _ (Nat.le_mul_of_pos_right _
    (c.ambient.pos (Scales.mk d).P_pos (Nat.succ_pos _)))
  exact h.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _))

theorem affordable_limits {r : Rates} {p : Monomial} (H : Support c r p j)
    (hw : x.width ≤ p.eval (Scales.mk d).P j.measure) (ha : Affordable F hd c x.order) :
    Table.Limits F c r x.numbered x.table := by
  rw [Affordable,x.order_eq,F.topCount_eq,F.meanCount_eq] at ha
  apply general_limits x H hw _ ha.2
  exact ha.1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.add_le_add_left F.mean_bound _) _))

end GI.Faithful.Ordinary.Matching
