module

public import Isomorphism.LogSquared.Feedback.Compile

@[expose] public section

/-!
# Selecting one of two child programs after a degree header

The tag is read after the self-delimiting degree. Each branch gets
the original header and its own untagged input.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.CoreRAM

namespace Switch

structure Port where
  d : ℕ
  tag : Bool
  data : Bits

def Port.wire (x : Port) := header x.d (x.tag :: x.data)
def Port.front (x : Port) := x.tag :: header x.d x.data

theorem order : Transform Port.wire Port.front := by
  intro α Γ e hw
  have h := readNat (n := fun i => (e i).d) (x := fun i => (e i).tag :: (e i).data) hw
  have bit := h.2.iteTop (Word.bit Γ true) (Word.bit Γ false)
  apply (bit.append (h.1.put.append (h.2.drop (Num.const Γ 1)))).congr
  intro i
  cases he : (e i).tag <;> simp [Port.front,header,he]

theorem switch (k : ℕ) (p q : Program) :
    ∃ (P : Program) (A b : ℕ), ∀ (x : Port) (v : Bits) (n : ℕ),
      Charge (if x.tag then p else q) k (header x.d x.data) v n →
      Charge P k x.wire v (1+A*(x.wire.length+1)^b+(3+n)) := by
  obtain ⟨r,A,b,hr⟩ := Transform.program (x := Port.wire) (y := Port.front) order
  refine ⟨(r k).seq (.branch (.top 0) (.seq (.op (.pop 0)) p) (.seq (.op (.pop 0)) q)),
    A,b,?_⟩
  intro x v n h s hs hc
  have pop := Executes.op (s.set 0 x.front) (.pop 0)
  simp only [Op.apply,Op.cost,State.set_here,Port.front,List.tail_cons,State.set_set] at pop
  apply (hr k x s hs).seq
  have run := h s hs hc
  rw [show 3+n = 1+(1+1+n) by omega]
  cases he : x.tag with
  | false =>
    simp only [he,Bool.false_eq_true,ite_false] at run
    exact RunsTo.choose_no (by simp [Test.eval,Port.front,he]) (pop.within.seq run)
  | true =>
    simp only [he,ite_true] at run
    exact RunsTo.choose_yes (by simp [Test.eval,Port.front,he]) (pop.within.seq run)

end Switch

end GI.LogSquared.Feedback
end
