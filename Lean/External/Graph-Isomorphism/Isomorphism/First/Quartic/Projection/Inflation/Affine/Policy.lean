module

public import Isomorphism.Quartic.Affine.Nonprincipal.Semantic
public import Isomorphism.Quartic.Affine.Nonprincipal.Charge
public import GIReduce.Vector.Affine.Cuts.Charge

@[expose] public section

/-!
# A uniform affine procedure with a replaceable perfect-section solver

The semantic charge counts requests. It includes the actual search
rounds, the inspected sections and one perfect-section call. The RAM
implementation of that call has its own polynomial bound at the
quartic scale. All downstream descent operations use the returned
generator list, including its order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.Tables

variable {i b : ℕ} (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)

def LinearRoutine := Routine (fun z : LinearCase i => z.d) (fun z => z.cap)
  LinearCase.packet (fun z => Solvable.reply z.u
    ((L z.d).run z.M z.h z.hn z.hs z.v z.w).answer)

def NonlinearRoutine := Routine (fun z : NonprincipalCase i => z.d) (fun z => z.cap)
  (fun z => z.input) (fun z => Solvable.reply z.u
    (s.run z.x z.h z.hn z.hs z.noOrigin).answer)

section Leaf

variable {p d N : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}

def dispatch (x : Job M) (h : M.Envelope i N) (hn : 0 < M.dimension)
    (hs : M.action.Simple) : x.Reply × ℕ :=
  match he : x.origin with
  | some v =>
    let r := (L d).run M h hn hs v (x.target + v)
    (x.finish r.answer (r.exact.trans (x.linear_fiber he).symm),1+r.charge)
  | none =>
    let ho := x.origin_none he
    (s.run x h hn hs ho,1 + Nonprincipal.charge x hs ho)

def localPower (b : ℕ) := max 1 (max b 26) + 1

theorem dispatch_bound (hL : ∀ d, (L d).Priced b) (x : Job M)
    (h : M.Envelope i N) (hn : 0 < M.dimension) (hs : M.action.Simple) :
    (dispatch L s x h hn hs).2 ≤ projectedCap d N ^ localPower b := by
  have h₂ : 2 ≤ projectedCap d N := (by decide : 2 ≤ 16).trans
    (h.large.trans (Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos))
  have ho := Size.one (show 1 ≤ projectedCap d N by omega)
  rw [dispatch]
  split
  next v _ =>
    exact Size.plus h₂ ho
      (Size.up h₂ (hL d M h hn hs v (x.target+v)) (le_max_left _ _))
  next he =>
    exact Size.plus h₂ ho
      (Size.up h₂ (Nonprincipal.charge_bound x hs (x.origin_none he) h) (le_max_right _ _))

end Leaf

def policy (d : ℕ) : Procedures d i where
  select := (selector d i).run
  simple := dispatch L s

def requestPower (b : ℕ) := 7 + max 40 (localPower b)

theorem policy_priced (hL : ∀ d, (L d).Priced b) (d : ℕ) :
    (policy L s d).solver.Priced (requestPower b) := by
  apply Procedures.priced
  intro t
  constructor
  · intro _ _ _ _ _ M h hn
    exact (selector_priced d i M h hn).trans (Nat.pow_le_pow_right
      (Nat.mul_pos (Scales.mk d).F_pos ((by decide : 0 < 16).trans_le h.large)) (le_max_left _ _))
  · intro _ _ _ _ _ M x h hn hs
    exact (dispatch_bound L s hL x h hn hs).trans (Nat.pow_le_pow_right
      (Nat.mul_pos (Scales.mk d).F_pos ((by decide : 0 < 16).trans_le h.large)) (le_max_right _ _))

end GI.RAM.First.Quartic.Inflation.Affine.Descent
