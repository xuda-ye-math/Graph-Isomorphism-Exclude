module

public import GIMachine.Window.LogSquared.Leaf
public import GIReduce.Bound.LogSquared.Cyclic.Sweep

@[expose] public section

/-!
# Bit implementation of every short comparison in the cyclic sweep

The ports are fixed before choosing the top, the prime or the degree.
This theorem pays for the window itself. Enumerating the layer and
lifting its answer are distinct operations of the enclosing algorithm.
-/

namespace GI.RAM.LogSquaredWindow
open GI.Faithful GI.Faithful.Window GI.LogSquared
open GI.LogSquaredBudget (coefficient domain)
open GI.RAM.Stacks

def OnLayer (ports : Ports) (B : Cyclic.Block) (code : Program) :=
  ∀ d (q : Task) hn hg s, ports.ready s →
    RunsTo code (s.set ports.input q.encode)
      (s.set ports.output (q.respond (B.solve d q hn hg))) (scale d ^ B.fee)

theorem cyclic {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f) (ports : Ports) :
    ∃ (B : Cyclic.Block) (code : Program), OnLayer ports B code := by
  obtain ⟨code,a,b,run⟩ := h.quadraticPacket ports
  let i := coefficient 2 a + 2*b
  let j := 128*coefficient 2 a + (2*2+3)*b
  have result : ∀ d (q : Task), q.n ≤ d^2 → q.gens.length ≤ q.n^2 →
      ∃ r : q.Reply, q.Valid r ∧ ∀ s, ports.ready s →
        RunsTo code (s.set ports.input q.encode) (s.set ports.output (q.respond r))
          (scale d ^ (i+j)) := by
    intro d q hn hg
    obtain ⟨r,hr,_,hc⟩ := run q hg
    have hd : d ≤ domain d 0 :=
      (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hf := HJ.domain_price (hn.trans (Nat.pow_le_pow_left hd 2)) a b
    exact ⟨r,hr,fun s hs => (hc s hs).mono (hf.trans (zero_price i j d))⟩
  choose solve valid paid using result
  exact ⟨⟨i+j,solve,valid⟩,code,paid⟩

end GI.RAM.LogSquaredWindow
