module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Trace.Steps

@[expose] public section

/-!
# Induction on the available height

The main routine, the commuting routine and the narrow routine have
different depth allowances. The same height parameter controls both
the generator reserve and the transition bound. This lets all three
proofs use ordinary induction on a single natural number.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control

open GI.FiniteAlgebra.Dispatch.Cost
open GI.FiniteAlgebra

abbrev engine (X : Job) (D : ℕ) := Dispatch.Affine.engine.{0,0,0} X.p X.P D

abbrev selector (X : Job) := Dispatch.effective.{0,0,0} X.p X.P

abbrev small (X : Job) (D k : ℕ) :=
  fun (N : Dispatch.Frame.{0,0,0} X.p X.P) (x : Dispatch.Affine N)
    (hn : 0 < N.dimension) (_ : N.dimension ≤ k) (hD : N.dimension ≤ D) =>
      (engine X D).positive (selector X) N x hn hD

def Regular (h : ℕ) : Prop :=
  ∀ (X : Job) (D : ℕ) (c : Capacity X.P) (hn : 0 < X.N.dimension)
    (hD : X.N.dimension ≤ D), Fits c X.N h → 4*X.N.dimension+1 ≤ h →
    Ticket X c (price h (X.N.dimension^30)) (main X)
      ((engine X D).positive (selector X) X.N X.x hn hD).answer

def Commutative (h : ℕ) : Prop :=
  ∀ (X : Job) (D : ℕ) (c : Capacity X.P) (hn : 0 < X.N.dimension)
    (hD : X.N.dimension ≤ D) (ha : X.N.Abelian), Fits c X.N h → X.N.dimension ≤ h →
    Ticket X c (price h X.N.dimension) (abelian X)
      ((engine X D).abelian (selector X) X.N X.x hn hD ha).answer

def Restricted (h : ℕ) : Prop :=
  ∀ (X : Job) (D : ℕ) (c : Capacity X.P) (hn : 0 < X.N.dimension)
    (hD : X.N.dimension ≤ D) (k : ℕ) (B : X.N.Family k),
    Fits c X.N h → X.N.dimension+3*k+2 ≤ h →
    k ≤ bound X.toFrame c → FamilySize c B →
    Ticket X c (price h (X.N.dimension*k^29)) (narrow X k B)
      ((engine X D).narrow k (small X D k) X.N X.x hn hD B).answer

structure Level (h : ℕ) : Prop where
  regular : Regular h
  commutative : Commutative h
  restricted : Restricted h

namespace Level

theorem zero : Level 0 := by
  constructor
  · intro X D c hn hD fit ht
    omega
  · intro X D c hn hD ha fit ht
    omega
  · intro X D c hn hD k B fit ht
    omega

variable {h : ℕ} (old : Level h)

include old

set_option maxHeartbeats 700000 in
theorem commuting : Commutative (h+1) := by
  intro X D c hn hD ha fit ht
  have hs : Dispatch.Frame.SimpleChoice.fits X.N ((selector X).abelian X.N hn ha) :=
    X.N.abelian_fits hn ha
  have step : ∀ z, valid (prepend 2
      (forward X.packet (simple X ((selector X).abelian X.N hn ha)) z)) :=
    fun z => Abelian.ok ⟨⟨X,hn,z⟩,ha⟩
  erw [Dispatch.Engine.abelian]
  cases he : (selector X).abelian X.N hn ha with
  | base s =>
    rw [he] at step
    exact Ticket.terminal (X := X) fit hn s (step _)
  | cut C =>
    rw [he] at step hs
    refine Ticket.divide (X := X) fit hn 2 X.packet (Scale.abelian (X := X) fit)
      C hs 2 (by decide) (abelian (X.quotient C)) C.lower.dimension C.upper.dimension
      C.sum_eq.le _ _ (step _) ?_ ?_
    · have le : C.upper.dimension ≤ h := by have := C.upper_lt; omega
      exact old.commutative (X.quotient C) D c C.upper_pos (C.upper_lt.le.trans hD)
        (C.upper_abelian ha) ((fit.upper C).weaken (Nat.le_succ _)) le
    · intro b hb tiny
      have le : C.lower.dimension ≤ h := by have := C.lower_lt; omega
      exact old.commutative (X.residual C b hb) D c C.lower_pos (C.lower_lt.le.trans hD)
        ((Dispatch.Frame.Section.inside (N := C.lower) b.generators).abelian (C.lower_abelian ha)) tiny le

omit old in
theorem width_pos (X : Job) (hn : 0 < X.N.dimension) (k : ℕ) (B : X.N.Family k) :
    0 < k := by
  by_cases h : X.N.dimension ≤ k
  · exact hn.trans_le h
  · exact (B.cut (Nat.lt_of_not_ge h)).lower_pos.trans_le (B.cut_small _)

set_option maxHeartbeats 900000 in
theorem narrowing : Restricted (h+1) := by
  intro X D c hn hD k B fit ht hk hb
  have step : ∀ z, valid (prepend 3
      (forward (narrowBody X k B) (reduce X k B) z)) :=
    fun z => Narrow.ok ⟨X,k,B,z⟩
  have pos : 0 < X.N.dimension*k^29 := Nat.mul_pos hn (pow_pos (width_pos X hn k B) _)
  have size := Scale.narrow (X := X) fit k B hk hb
  rw [narrow_eq] at size ⊢
  erw [Dispatch.Engine.narrow]
  split
  next hs =>
    simp only [reduce,dite_eq_left hs] at step
    have t := old.regular X D c hn hD (fit.weaken (Nat.le_succ _)) (by omega)
    refine Ticket.enter (X := X) fit (step _) size t.short t.trace ?_
    have he := price.mono h (Dispatch.Engine.pay hs)
    have hm := price.next h pos
    omega
  next hs =>
    let C := B.cut (Nat.lt_of_not_ge hs)
    have pay : C.lower.dimension*k^29 + C.upper.dimension*k^29 ≤ X.N.dimension*k^29 := by
      rw [← add_mul,C.sum_eq]
    simp only [reduce,dite_eq_right hs] at step
    refine Ticket.divide (X := X) fit pos 3 (narrowBody X k B) size C (hb.cut _)
      1 (by decide) (narrow (X.quotient C) k (B.upper C))
      (C.lower.dimension*k^29) (C.upper.dimension*k^29) pay _ _ (step _) ?_ ?_
    · have le : C.upper.dimension + 3*k + 2 ≤ h := by have := C.upper_lt; omega
      exact old.restricted (X.quotient C) D c C.upper_pos (C.upper_lt.le.trans hD)
        k (B.upper C) ((fit.upper C).weaken (Nat.le_succ _)) le hk (hb.upper C)
    · intro b hv tiny
      have hl : C.lower.dimension ≤ k := B.cut_small _
      have le : 4*C.lower.dimension + 1 ≤ h := by omega
      have t := old.regular (X.residual C b hv) D c C.lower_pos (C.lower_lt.le.trans hD)
        tiny le
      exact t.mono (price.mono h (Dispatch.Engine.pay hl))

end Level

variable {h : ℕ}


theorem Ticket.branches {X : Job} {c : Capacity X.P} {a b : ℕ}
    (fit : Fits c X.N (h+1)) (s : List X.N.G) (hs : s.length ≤ c.g)
    (cap : ℕ) (hi : (listGroup s).index ≤ cap)
    (hc : cap ≤ (bound X.toFrame c)^29)
    (header : Bits) (hh : header.length ≤ (bound X.toFrame c)^16)
    (ha : 0 < a) (hb : 0 < b) (pay : cap*a ≤ b)
    (accept : ∀ out, valid (prepend 1 (forward X.packet (beginBatch X s cap header) out)))
    (solve : ∀ w : X.N.G, Dispatch.Result
      {g : listGroup s | g.val * w ∈ X.x.solutions} 0 a)
    (child : ∀ w, Ticket (X.restrict s w) c (price h a)
      (header ++ (X.restrict s w).packet) (solve w).answer) :
    Ticket X c (price (h+1) b) (main X)
      (Control.short X.toFrame (X.N.branch s hi X.x.closed solve).answer) := by
  rw [Branch.branch_answer X.toFrame s hi X.x.closed solve]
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
    refine Ticket.divide (X := X) fit pos 1 X.packet (Scale.main (X := X) fit)
      C hs 1 (by decide) (main (X.quotient C)) (C.lower.dimension^30) (C.upper.dimension^30)
      (Dispatch.Engine.cut_budget C.sum_eq) _ _ (step _) ?_ ?_
    · have le : 4*C.upper.dimension+1 ≤ h := by have := C.upper_lt; omega
      exact old.regular (X.quotient C) D c C.upper_pos (C.upper_lt.le.trans hD)
        ((fit.upper C).weaken (Nat.le_succ _)) le
    · intro b hb tiny
      have le : 4*C.lower.dimension+1 ≤ h := by have := C.lower_lt; omega
      exact old.regular (X.residual C b hb) D c C.lower_pos (C.lower_lt.le.trans hD) tiny le
  | commuting s hi ha =>
    rw [he] at hs step
    have bg : s.length ≤ c.g := le_trans hs fit.degree
    have hh : (Codec.nat.put 2).length ≤ (bound X.toFrame c)^16 := by
      rw [Codec.nat_length]
      exact (by decide : 2+1 ≤ 2^16).trans (Nat.pow_le_pow_left (Scale.two _ _ _) _)
    refine Ticket.branches (X := X) fit s bg _ hi (Scale.commutingCap (F := X.toFrame) fit)
      (Codec.nat.put 2) hh hn pos (by rw [pow_succ _ 29]) step _ ?_
    intro w
    exact old.commutative (X.restrict s w) D c hn hD ha
      ((fit.restrict s hs).weaken (Nat.le_succ _)) (by change X.N.dimension ≤ h; omega)
  | blocks s m hm hi B =>
    rw [he] at hs step
    have hb : FamilySize c B := ⟨hs.2.1.trans fit.pairCount,hs.2.2.1⟩
    have tiny := fit.expand s hs.2.2.2
    have hg : s.length ≤ c.g := by
      have he : (X.N.restrict s).gens.length = s.length := by
        simp only [Dispatch.Frame.restrict,Transport.asMembers,List.length_map,List.length_attach]
      exact he.symm.le.trans tiny.count
    let k := X.N.dimension / m
    have hk : k ≤ bound X.toFrame c :=
      (Nat.div_le_self _ _).trans ((Nat.le_succ _).trans (Scale.dimension (F := X.toFrame) fit))
    have hp : 0 < X.N.dimension*k^29 :=
      Nat.mul_pos hn (pow_pos (width_pos (X.restrict s 1) hn k B) _)
    have hh := Scale.narrowHeader (F := X.toFrame.restrict s) tiny k B hk hb
    refine Ticket.branches (X := X) fit s hg _ hi
      (Scale.blockCap (F := X.toFrame) fit m (hs.1.trans hs.2.1))
      (narrowHeader (X.toFrame.restrict s) k B) hh hp pos
      (Dispatch.Engine.branch_budget _ m hm) step _ ?_
    intro w
    have le : X.N.dimension+3*k+2 ≤ h := by
      have : k < X.N.dimension := Nat.div_lt_self hn hm
      omega
    exact old.restricted (X.restrict s w) D c hn hD k B tiny le hk hb

theorem all (h : ℕ) : Level h := by
  induction h with
  | zero => exact zero
  | succ h ih => exact ⟨ih.positive,ih.commuting,ih.narrowing⟩

end Level
end GI.RAM.First.Quartic.Inflation.Solvable.Control
