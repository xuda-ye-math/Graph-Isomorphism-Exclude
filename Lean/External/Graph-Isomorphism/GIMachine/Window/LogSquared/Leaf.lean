module

public import GIMachine.Window.LogSquared.Direct
public import GIReduce.Bound.LogSquared.Dispatch

@[expose] public section

/-!
# Supplying the dispatcher with one fixed short-domain implementation

The choice of an auxiliary size below belongs entirely to the proof.
The same program receives just the ordinary payload, including when the
same question is reached at two different depths of a dialogue.
-/

namespace GI.RAM.LogSquaredWindow
open GI.Faithful GI.Faithful.Window GI.LogSquared
open GI.LogSquaredBudget (domain)

variable {t : ℕ}

def Implements (k : ℕ) (D : Direct t) (code : Program) : Prop :=
  ∀ d (x : Faithful.Input d), x.degree ≤ (d+2)^t →
    ∀ s : State, s.reg 0 = x.payload.encode → Window.scratch k s →
      RunsTo code s (s.set 0 (x.encodeReply (D.answer x))) (scale d ^ D.fee)

theorem zero_price (a b d : ℕ) :
    LogSquaredBudget a b 0 d ≤ scale d ^ (a+b) := by
  rw [LogSquaredBudget.scale,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Scales.mk d).two_le_P _)

theorem leaf {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f) (k t : ℕ)
    (ht : 0 < t) : ∃ (D : Direct t) (code : Program), Implements k D code := by
  obtain ⟨code,a,b,run⟩ := installed h k t
  have answers : ∀ d (x : Faithful.Input d), ∃ r : x.Reply, x.Good r ∧
      (x.degree ≤ (d+2)^t → ∀ s : State, s.reg 0 = x.payload.encode → Window.scratch k s →
        RunsTo code s (s.set 0 (x.encodeReply r)) (scale d ^ (a+b))) := by
    intro d x
    by_cases small : x.degree ≤ (d+2)^t
    · have hm : d+2 ≤ domain d 0 := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      obtain ⟨r,hr,hrun⟩ := run d 0 x (small.trans (Nat.pow_le_pow_left hm _))
      exact ⟨r,hr,fun _ s hi hs => (hrun s hi hs).mono (zero_price a b d)⟩
    · have big : x.degree ≤ domain d (2^x.degree) := by
        have hlog := Nat.clog_mono_right 2 (Nat.le_add_right (2^x.degree) 2)
        rw [Nat.clog_pow _ _ (by decide)] at hlog
        exact (hlog.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (by omega))
      obtain ⟨r,hr,_⟩ := run d _ x (big.trans (Nat.le_self_pow ht.ne' _))
      exact ⟨r,hr,fun h' => False.elim (small h')⟩
  choose reply good fits using answers
  exact ⟨⟨a+b,fun {d} => reply d,fun {d} => good d⟩,code,fits⟩

theorem dispatch {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f) (k : ℕ)
    (p : DomainBounds) : ∃ (D : Direct (cutoff p)) (code : Program), Implements k D code :=
  leaf h k _ (Nat.succ_pos _)

end GI.RAM.LogSquaredWindow
