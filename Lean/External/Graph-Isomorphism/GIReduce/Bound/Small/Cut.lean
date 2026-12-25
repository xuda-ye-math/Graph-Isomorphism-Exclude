module

public import GIReduce.Bound.Small.Ordinary

@[expose] public section

/-!
# Omitting the first reduction for a qualifying input

Test the exact ambient log order by a sift on the supplied faithful
generators. A qualifying input is already a legal first request and
can be forwarded unchanged. For the other inputs a capped Schreier
traversal still solves all pairs with a sufficiently small relative
index in at least one direction.
-/

namespace GI.Faithful

open GI.Bound GI.Service

variable {d : ℕ}

namespace Input

variable (x : Input d)

def domain : Domain x.cover.group (Fin x.degree) where
  ρ := RightAction.ofPerm x.cover.group.subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact x.cover.group.subtype_injective
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def computedLog := Nat.clog 2 (x.domain.order x.cover.generators)

theorem computedLog_eq : x.computedLog = x.logOrder := by
  rw [computedLog,Domain.order_eq,x.cover.generated,Subgroup.card_top,← x.cover.order,
    x.faithful,Subgroup.card_bot,one_mul,Internal.logOrder]

def SelfFits (p : Parameters) : Prop :=
  p.domains.First (Scales.mk d) x.degree x.measure x.computedLog

instance (p : Parameters) : Decidable (x.SelfFits p) := by
  unfold SelfFits DomainBounds.First
  infer_instance

def asFirst (p : Parameters) (h : x.SelfFits p) : p.First x :=
  ⟨x.toInternal,x.computedLog,x.computedLog_eq,h⟩

def firstCap := projectedCap d (x.degree+2)

theorem firstCap_min (hd : 5 ≤ d) : 16 ≤ x.firstCap :=
  (x.cap_min hd).trans (Nat.mul_le_mul_right _ (Scales.mk d).W_le_F)

def BeyondCut (p : Parameters) : Prop :=
  1 < x.degree ∧ (Scales.mk d).P < x.degree + 2 ∧ ¬ x.SelfFits p ∧
    x.firstCap < Relative.smaller x.left x.right

theorem not_first (p : Parameters) (h : x.BeyondCut p) :
    ¬ p.domains.First (Scales.mk d) x.degree x.measure x.logOrder := by
  rw [← x.computedLog_eq]
  exact h.2.2.1

theorem declined {B : ℕ} (h : x.scan B = none) :
    B < Relative.smaller x.left x.right := by
  apply lt_of_not_ge
  intro he
  have hh := (x.scan_iff B).mpr he
  rw [h] at hh
  exact Bool.false_ne_true hh

def cutFee (e : ℕ) := SmallWork.scan x.firstCap e

theorem cutFee_bound (hd : 5 ≤ d) (e : ℕ) :
    x.cutFee e ≤ (Unlisted.charge e).eval (Scales.mk d).F (x.degree+2) := by
  rw [Unlisted.charge_eq]
  have hm := x.firstCap_min hd
  exact GI.Tables.Size.up (by omega : 2 ≤ x.firstCap) (SmallWork.scan_bound hm e)
    (by unfold SmallWork.exponent; omega)

end Input

structure LargeCut (p : Parameters) (d : ℕ) where
  expand (x : Input d) : x.BeyondCut p → Query (fun j : p.First x => j.val.Reply) x.Reply

namespace LargeCut

variable {p : Parameters} {e : ℕ} (A : LargeCut p d)

def Correct : Prop :=
  ∀ (x : Input d) h (f : ∀ j : p.First x, j.val.Reply),
    (∀ j ∈ (A.expand x h).requests f, j.val.Good (f j)) →
      x.Good ((A.expand x h).run f)

def Priced : Prop :=
  ∀ (x : Input d) h (f : ∀ j : p.First x, j.val.Reply),
    Query.Within (fun j => j.val.measure) f (A.expand x h)
      (p.first.limits (Scales.mk d) (x.degree + 2))

def extend (e : ℕ) : Cut (p.withTests e) d where
  expand x hs hp :=
    .charge (x.cutFee e) <|
      if ha : x.SelfFits p then .ask (x.asFirst p ha) .done
      else
        match he : x.scan x.firstCap with
        | some r => .done r
        | none => A.expand x ⟨hs,hp,ha,x.declined he⟩

theorem correct (h : A.Correct) : (A.extend e).Correct := by
  intro x hs hp f hf
  dsimp only [extend, Query.run, Query.requests] at hf ⊢
  by_cases ha : x.SelfFits p
  · rw [dite_eq_left ha] at hf ⊢
    exact hf (x.asFirst p ha) List.mem_cons_self
  rw [dite_eq_right ha] at hf ⊢
  split at *
  · exact x.scan_good ‹_›
  exact h _ _ f hf

theorem priced (hd : 5 ≤ d) (h : A.Priced) : (A.extend e).Priced := by
  intro x hs hp f
  have hu := Monomial.plus_eval (Unlisted.charge e) p.first.work (Scales.mk d).F_pos
    (show 2 ≤ x.degree + 2 by omega)
  have hf := (Nat.add_le_add (x.cutFee_bound hd e) (Nat.zero_le _)).trans hu
  dsimp only [extend,Query.Within,Query.localCost,Query.requests]
  split
  · rename_i ha
    refine ⟨hf,p.first.calls.pos (Scales.mk d).P_pos (by omega),?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with h | h
    · subst j; exact ha.1
    exact nomatch h
  split
  · exact ⟨hf,Nat.zero_le _,fun _ hr => nomatch hr⟩
  obtain ⟨hw,hc,hs⟩ := h x _ f
  exact ⟨(Nat.add_le_add (x.cutFee_bound hd e) hw).trans hu,hc,hs⟩

end LargeCut
end GI.Faithful
