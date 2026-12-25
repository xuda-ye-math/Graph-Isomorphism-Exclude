module

public import GIMachine.Window.LogSquared.Packet
public import GIMachine.Window.Quartic.Recover
public import GIMachine.Window.Registered
public import GIMachine.WindowInput.Paired
public import GIReduce.Bound.LogSquared.String

@[expose] public section

/-!
# A short faithful intersection with the original caller registers

The saved degree in register 25 is live across the string call. The old
projection and generator compressor work for every valid packet. Only
their polynomial reserve is used, independent of the former solver.
-/

namespace GI.RAM.LogSquaredWindow
open GI.Faithful GI.Faithful.Window GI.LogSquaredBudget


theorem work_bound {M T a b e f N d : ℕ}
    (hm : M ≤ LogSquaredBudget a b N d) (ht : T ≤ LogSquaredBudget e f N d) (C : ℕ) :
    1+M^10+(1+T+C*(M^12)^120) ≤ LogSquaredBudget
      ((0+a*10)+(0+e+(0+a*12*120))) ((1+b*10+1)+(1+f+1+(C+b*12*120)+1)+1) N d := by
  have h₁ := constant 1 N d
  exact sum (sum h₁ (power hm 10))
    (sum (sum h₁ ht) (product (constant C N d) (power (power hm 12) 120)))

theorem fixed_price (a b e f C : ℕ) :
    ∃ u v, ∀ N d M T, M ≤ LogSquaredBudget a b N d → T ≤ LogSquaredBudget e f N d →
      1+M^10+(1+T+C*(M^12)^120) ≤ LogSquaredBudget u v N d :=
  ⟨_,_,fun _ _ _ _ hm ht => work_bound hm ht C⟩

theorem installed {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f) (k t : ℕ) :
    ∃ code a b, ∀ d N (x : Faithful.Input d), x.degree ≤ domain d N ^ t →
      ∃ r : x.Reply, x.Good r ∧ ∀ s : State, s.reg 0 = x.payload.encode → Window.scratch k s →
        RunsTo code s (s.set 0 (x.encodeReply r)) (LogSquaredBudget a b N d) := by
  obtain ⟨call,e,f',solve⟩ := h.directPacket (Window.ports (k+1)) t
  obtain ⟨a,b,price⟩ := fixed_price (2*t) (4*t+17) e f' (Window.Compact.coefficient (k+1)+4)
  refine ⟨.seq WindowInput.paired (.seq call (Window.recover k)),a,b,?_⟩
  intro d N x hx
  obtain ⟨r,hr,_,run⟩ := solve d N x hx
  refine ⟨restore x r,restore_good x r hr,fun s hi he => ?_⟩
  have hp := WindowInput.paired_run x s hi (fun i hl hu => he i (.inl ⟨hl,hu⟩))
  have stage := Window.scratch.vacant he
  have live := stage.1.retain (ones x.degree)
  have hu := run _ live.ports_ready
  simp only [Window.ports] at hu
  rw [Window.set_order _ (show 1 < 25 by decide),
    Window.set_order _ (show 0 < 25 by decide)] at hu
  have hr' := QuarticWindow.recover_run x hr stage (le_refl ((task x).size^12))
  have all := hp.seq (hu.seq hr')
  rw [State.set_set] at all
  exact all.mono (price N d _ _ (square_size x hx) le_rfl)

end GI.RAM.LogSquaredWindow
