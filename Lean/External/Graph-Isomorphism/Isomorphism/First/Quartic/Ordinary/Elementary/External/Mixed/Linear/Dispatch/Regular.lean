module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Narrow

@[expose] public section

/-!
# Regular calls and closure of the induction

Cuts use the smaller dimensions in the two calls.
A block branch reserves the added generators for its restricted
group. In both subgroup branches the ordered transversal is bounded
by the corresponding index estimate.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Derivation
open GI.FiniteAlgebra.Dispatch.Cost
open Solvable.Control (forward price bound room short_bound compressed)

open GI.FiniteAlgebra

variable {h : ℕ}

theorem Ticket.branches {X : Job} {extra : ℕ} {c : Capacity X.P} {a b : ℕ}
    (fit : Reserve X c (h+1)) (s : List X.N.G) (hs : s.length ≤ c.g)
    (cap : ℕ) (hi : (listGroup s).index ≤ cap)
    (hc : cap ≤ (bound X.toFrame c)^29)
    (header : Bits) (hh : header.length ≤ (bound X.toFrame c)^16)
    (ha : 0 < a) (hb : 0 < b) (pay : cap*a ≤ b)
    (accept : ∀ out, valid (prepend 1 (forward X.packet (beginBatch X s cap header) out)))
    (solve : ∀ w : X.N.G, Dispatch.Result
      {g : listGroup s | g.val * w ∈ X.request.solutions} extra a)
    (child : ∀ w, Ticket (X.restrict s w) c (price h a)
      (header ++ (X.restrict s w).packet) (solve w).answer) :
    Ticket X c (price (h+1) b) (main X)
      (Solvable.Control.short X.toFrame (X.N.branch s hi X.request.closed solve).answer) := by
  rw [Branch.branch_answer X.toFrame s hi X.request.closed solve]
  exact Ticket.batch (X := X) fit s hs cap hi hc header hh (fun w => (solve w).answer)
    ha hb pay (accept _) child

namespace Level

set_option maxHeartbeats 1200000 in
theorem positive (old : Level h) : Regular (h+1) := by
  intro X D c hn hD fit ht
  have hs : Dispatch.Frame.Decision.fits X.N ((selector X).choose X.N hn) :=
    Dispatch.Frame.search_fits hn
  have step : ∀ z, valid (prepend 1
      (forward X.packet (select X ((selector X).choose X.N hn)) z)) :=
    fun z => Positive.ok ⟨X,hn,z⟩
  have pos : 0 < X.N.dimension^30 := pow_pos hn _
  erw [Dispatch.Engine.positive]
  cases he : (selector X).choose X.N hn with
  | cut C =>
    rw [he] at hs step
    refine Ticket.divide (X := X) fit pos hD 1 X.packet (SizeBound.main fit)
      C hs 1 (by decide) (Codec.nat.put 1) (tag_length X.toFrame c 1 (by decide))
      (C.lower.dimension^30) (C.upper.dimension^30)
      (Dispatch.Engine.cut_budget C.sum_eq) _ _ (step _) ?_ ?_
    · have le : 4*C.lower.dimension+1 ≤ h := by have := C.lower_lt; omega
      exact old.regular (X.lower C) D c C.lower_pos (C.lower_lt.le.trans hD)
        ((fit.lower C hs).weaken (Nat.le_succ _)) le
    · intro b tiny
      have le : 4*C.upper.dimension+1 ≤ h := by have := C.upper_lt; omega
      exact old.regular (X.second C b) D c C.upper_pos (C.upper_lt.le.trans hD) tiny le
  | commuting s hi ha =>
    rw [he] at hs step
    have bg : s.length ≤ c.g := le_trans hs fit.fit.degree
    have hh : (Codec.nat.put 2).length ≤ (bound X.toFrame c)^16 := by
      rw [Codec.nat_length]
      exact (by decide : 2+1 ≤ 2^16).trans (Nat.pow_le_pow_left (Scale.two _ _ _) _)
    refine Ticket.branches (X := X) fit s bg _ hi (Scale.commutingCap (F := X.toFrame) fit.fit)
      (Codec.nat.put 2) hh hn pos (by rw [pow_succ _ 29]) step _ ?_
    intro w
    exact old.commutative (X.restrict s w) D c hn hD ha
      ⟨(fit.fit.restrict s hs).weaken (Nat.le_succ _),
        (X.restrict_counts s w).le.trans fit.rows⟩ (by change X.N.dimension ≤ h; omega)
  | blocks s m hm hi B =>
    rw [he] at hs step
    have hb : FamilySize c B := ⟨hs.2.1.trans fit.fit.pairCount,hs.2.2.1⟩
    have tiny := fit.fit.expand s hs.2.2.2
    have hg : s.length ≤ c.g := by
      have he : (X.N.restrict s).gens.length = s.length := by
        simp only [Dispatch.Frame.restrict,Transport.asMembers,List.length_map,List.length_attach]
      exact he.symm.le.trans tiny.count
    let k := X.N.dimension / m
    have hk : k ≤ bound X.toFrame c :=
      (Nat.div_le_self _ _).trans ((Nat.le_succ _).trans (Scale.dimension (F := X.toFrame) fit.fit))
    have hp : 0 < X.N.dimension*k^29 :=
      Nat.mul_pos hn (pow_pos (width_pos (X.restrict s 1) hn k B) _)
    have hh := Scale.narrowHeader (F := X.toFrame.restrict s) tiny k B hk hb
    refine Ticket.branches (X := X) fit s hg _ hi
      (Scale.blockCap (F := X.toFrame) fit.fit m (hs.1.trans hs.2.1))
      (narrowHeader (X.toFrame.restrict s) k B) hh hp pos
      (Dispatch.Engine.branch_budget _ m hm) step _ ?_
    intro w
    have le : X.N.dimension+3*k+2 ≤ h := by
      have : k < X.N.dimension := Nat.div_lt_self hn hm
      omega
    exact old.restricted (X.restrict s w) D c hn hD k B (fit.expand s hs.2.2.2 w) le hk hb

theorem all (h : ℕ) : Level h := by
  induction h with
  | zero => exact zero
  | succ h ih => exact ⟨ih.positive,ih.commuting,ih.narrowing⟩

end Level

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow
