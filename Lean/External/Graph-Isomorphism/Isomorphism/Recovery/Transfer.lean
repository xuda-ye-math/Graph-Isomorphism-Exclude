module

public import GIMachine.Graph.Recovery.Assemble
public import GIModel.LogSquared

@[expose] public section

/-!
# Plugging a clean witness service into the complete graph program

The budget supplied to the compiler dominates the original input length
and every single call. No numerical parameter becomes a machine input.
-/

namespace GI.Recovery

open Gadget RAM RAM.Recovery

def Service (p : Program) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ n d (G H : SimpleGraph (Fin n)) (r s : Rows n),
    Presents r G → Presents s H → DegreeBound G d → DegreeBound H d →
    ∃ a, Correct G H a ∧ RunsTo p (State.initial (encodeInput r s))
      (cleanOutput ((Codec.answer n).put a)) (F n d)

variable {n d : ℕ} {G H : SimpleGraph (Fin n)} {r s : Rows n}
    {p : Program} {F : ℕ → ℕ → ℕ}

theorem Service.square (service : Service p F) (hr : Presents r G) (hg : DegreeBound G d)
    {t : ℕ} (bound : ∀ k ≤ 4*n+1, F k (d+3) ≤ t) :
    ∃ a : Square G, TrialsRun p r a t := by
  have one (i y : Fin n) : ∃ a : Reply G i y, RunsTo p (State.initial (query r i y))
      (cleanOutput ((Codec.answer _).put a.val)) t := by
    obtain ⟨z,hz,run⟩ := service _ _ _ _ _ _
      (presents (source i) hr) (presents (target i y) hr)
      (numbered_degree _ hg) (numbered_degree _ hg)
    exact ⟨⟨z,hz⟩,run.mono (bound _ (order_le i.isLt))⟩
  exact ⟨fun i y => (one i y).choose,fun i y => (one i y).choose_spec⟩

/-- Including the original pair in the larger box avoids a monotonicity
requirement in the degree argument of the service. -/
theorem Service.compile (service : Service p F) :
    ∃ (q : Program) (A k : ℕ), ∀ n d (G H : SimpleGraph (Fin n)) w size,
      DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
      w.length ≤ size → (∀ j ≤ 4*n+1, F j (d+3) ≤ size) →
      FullAnswers q G H w (A*(size+1)^k) := by
  obtain ⟨q,A,k,compiled⟩ := Transcript.compile p
  refine ⟨q,A,k,?_⟩
  rintro n d G H _ size hg hh ⟨r,s,hr,hs,rfl⟩ hw bound
  obtain ⟨z,hz,run⟩ := service n (d+3) G H r s hr hs (hg.mono (by omega)) (hh.mono (by omega))
  obtain ⟨a,ha⟩ := service.square hr hg bound
  obtain ⟨b,hb⟩ := service.square hs hh bound
  let x : Transcript p :=
    ⟨n,G,H,r,s,size,z,a,b,hz,run.mono (bound n (by omega)),ha,hb⟩
  exact ⟨x.answer,x.correct,compiled x size hw le_rfl⟩

def rate (R : ℕ → ℕ) (a b n d : ℕ) := 2^(a*R d) * (n+2)^b

theorem rate_mono (R : ℕ → ℕ) (a b d : ℕ) {j n : ℕ} (h : j ≤ n) :
    rate R a b j d ≤ rate R a b n d :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

theorem pad (R : ℕ → ℕ) (a b n d : ℕ) :
    rate R a b n d ≤ rate R a (b+4) n d ∧ 3*(n+1)^3 ≤ rate R a (b+4) n d := by
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2)))
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 4 ≤ b+4 by omega))
    have extra : (n+2)^4 = 3*(n+1)^3 + (n^4 + 5*n^3 + 15*n^2 + 23*n + 13) := by ring
    rw [extra]
    exact Nat.le_add_right _ _

theorem absorb (R : ℕ → ℕ) (a b n d A k : ℕ) :
    A * (rate R a b n d + 1)^k ≤ rate R (a*k) ((b+1)*k+A) n d := by
  have pos : 1 ≤ rate R a b n d :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  have plus : rate R a b n d + 1 ≤ rate R a (b+1) n d := by
    refine le_trans (show _ ≤ rate R a b n d * 2 by omega) ?_
    unfold rate
    rw [pow_succ,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have ha : A ≤ (n+2)^A := Nat.lt_pow_self (by omega) |>.le
  refine (Nat.mul_le_mul ha (Nat.pow_le_pow_left plus k)).trans ?_
  unfold rate
  rw [mul_pow,← pow_mul,← pow_mul,pow_add,Nat.mul_right_comm a k,← Nat.mul_assoc]
  exact le_of_eq (by ring)

theorem Service.transfer (service : Service p F) (R : ℕ → ℕ) (a b : ℕ)
    (price : ∀ n d j, j ≤ 4*n+1 → F j (d+3) ≤ rate R a b n d) :
    ∃ (q : Program) (e f : ℕ), ∀ n d (G H : SimpleGraph (Fin n)) w,
      DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
      FullAnswers q G H w (rate R e f n d) := by
  obtain ⟨q,A,k,hq⟩ := service.compile
  refine ⟨q,a*k,(b+4+1)*k+A,?_⟩
  intro n d G H w hg hh hw
  obtain ⟨le,len⟩ := pad R a b n d
  obtain ⟨z,hz,run⟩ := hq n d G H w _ hg hh hw (hw.length_le.trans len)
    (fun j hj => (price n d j hj).trans le)
  exact ⟨z,hz,run.mono (absorb _ _ _ _ _ _ _)⟩

end GI.Recovery
