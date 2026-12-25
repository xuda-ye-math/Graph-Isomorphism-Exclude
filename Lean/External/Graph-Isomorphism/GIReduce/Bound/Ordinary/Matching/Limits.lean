module

public import GIReduce.Bound.Ordinary.Matching.Query
public import GIReduce.Bound.Ordinary.Order

@[expose] public section

/-!
# Uniform limits for quotient tables

The original and the projected action degrees can both enter the
packet polynomially. Only the logarithm of the packet size enters
the auxiliary degree.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Tables

def packet (p : Monomial) := (Monomial.mk 0 14).substitute p

def logs (p : Monomial) : Monomial := ⟨(packet p).param + (packet p).size + 1,1⟩

def bits (r : Rates) (p : Monomial) :=
  packet (r.localPrice.bits.substitute (packet p))

def base (r : Rates) (p : Monomial) :=
  (r.auxiliary.substitute (logs p)).plus ⟨0,0⟩

def work (r : Rates) (p : Monomial) :=
  (Problem.prices r).work.substitute p.asWork

def calls (r : Rates) (p : Monomial) :=
  (Problem.prices r).calls.substitute p

variable {G : Type} [Group G] {d m s n : ℕ} (x : Problem d m s n G)
    {j : Internal d} {F : Frame j} {c : Rules} {r : Rates} {p : Monomial}

structure Support (c : Rules) (r : Rates) (p : Monomial) (j : Internal d) : Prop where
  bits : (Matching.bits r p).eval (Scales.mk d).P j.measure ≤
    c.prices.bits.eval (Scales.mk d).P j.measure
  degree : (Matching.base r p).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ≤
    c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)

theorem packet_eval (p : Monomial) (T N : ℕ) :
    (packet p).eval T N = (p.eval T N)^14 := by
  rw [packet,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]

theorem general_limits (H : Support c r p j)
    (hw : x.width ≤ p.eval (Scales.mk d).P j.measure)
    (ht : Nat.clog 2 (Nat.card x.Q) ≤ F.scale * c.ambient.eval (Scales.mk d).P
      (Nat.clog 2 j.measure+1))
    (hi : F.topLog = 0 → Nat.clog 2 (Nat.card x.Q) ≤ (d+2+Nat.clog 2 j.measure)^c.index) :
    Table.Limits F c r x.numbered x.table := by
  have hm : x.table.measure x.numbered ≤ (packet p).eval (Scales.mk d).P j.measure := by
    rw [packet_eval]
    exact x.table_size.trans (Nat.pow_le_pow_left hw _)
  refine ⟨?_,ht,?_,hi⟩
  · apply le_trans _ H.bits
    rw [bits,packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (Monomial.mono_size _ _ hm) _
  · apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos F.maxLog))
    apply le_trans _ H.degree
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j))
    rw [Monomial.substitute_eval]
    refine Nat.add_le_add (Monomial.mono_size _ _ ?_) (by simp [Monomial.eval])
    rw [logs,Monomial.eval,pow_one]
    exact (packet p).log_substitute _ hm

theorem limits (H : Support c r p j)
    (hw : x.width ≤ p.eval (Scales.mk d).P j.measure)
    (ht : Nat.clog 2 (Nat.card x.Q) ≤ F.topLog) :
    Table.Limits F c r x.numbered x.table := by
  apply general_limits x H hw _ (fun h => (ht.trans h.le).trans (Nat.zero_le _))
  have hs : F.topLog ≤ F.scale := by unfold Frame.scale; omega
  exact (ht.trans hs).trans (Nat.le_mul_of_pos_right _
      (c.ambient.pos (Scales.mk d).P_pos (Nat.succ_pos _)))

variable [DecidableEq G] (T : Tables.Reduction r d)
    (h : Table.Limits F c r x.numbered x.table) (f : ∀ u : F.Request c, u.val.Reply)

theorem cost (hd : 5 ≤ d) (hp : T.Priced) (hw : x.width ≤ p.eval (Scales.mk d).P j.measure) :
    (x.run T h).localCost f ≤ (work r p).eval (Scales.mk d).F j.measure ∧
    ((x.run T h).requests f).length ≤ (calls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨h₁,h₂,_⟩ := x.priced T h f hd hp
  rw [work,calls,Monomial.substitute_eval,Monomial.substitute_eval]
  exact ⟨h₁.trans (Monomial.mono_size _ _ (hw.trans (p.work_eval
    (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _))),
    h₂.trans (Monomial.mono_size _ _ hw)⟩

end GI.Faithful.Ordinary.Matching
