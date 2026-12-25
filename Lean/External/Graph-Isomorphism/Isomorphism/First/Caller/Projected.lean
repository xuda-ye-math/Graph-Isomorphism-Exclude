module

public import Isomorphism.First.Caller.Preamble
public import GIMachine.First.Return.Caller

@[expose] public section

/-!
# Completing the output of a first-coordinate table block

Every actual table generator belongs to the paired subgroup. Correctness
of the table reduction gives the short-list bound. These facts justify
the program that restores the missing second coordinates.
-/

noncomputable section

namespace GI.Graph.FirstPlans.ProjectedCaller

open GI.RAM GI.RAM.First GI.Tables

theorem recovered {w : Payload} {a : Tables.Answer w.baseGroup} {xs : w.Items}
    (perm : xs.Perm (w.ambient a)) : ∀ y ∈ xs, y ∈ listGroup w.body.1 := by
  intro y hy
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hy)
  exact z.property

variable {ctx inner : Interface} {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d}

def restore (B : Bank ctx) (L : Lift.Solver) (ht : ∀ d hd, (T d hd).Correct)
    (c : ProjectedCaller ctx inner T) : TableCaller ctx inner T where
  code := .seq c.code (.basic (Return.caller L ctx.slot B.start))
  A := 1+Return.A L B.start+c.A
  k := max (Return.E L) c.k
  run := by
    intro d hd w h hf g hg
    obtain ⟨xs,hx,run⟩ := c.run d hd w h hf g hg
    have hl := (w.firstTrace_correct h hf (T d hd) (ht d hd)
      (w.firstPlan_trace h hf (T d hd) g hg hx)).2
    rw [← pow_two] at hl
    refine ⟨xs,hx,?_⟩
    intro s hs hw
    obtain ⟨a,ha,ta⟩ := run s hs hw
    have he : ∀ i, B.start ≤ i → (s.set ctx.slot (projected w xs)).reg i = [] := by
      intro i hi
      rw [State.set_other _ (show i ≠ ctx.slot from (B.slot.trans_le hi).ne')]
      exact B.empty hs i hi
    obtain ⟨b,hb,tb⟩ := Return.caller_run L ctx.slot B.start B.slot w xs hf (recovered hx)
      hl (s.set ctx.slot (projected w xs)) (State.set_here ..) he
    rw [State.set_set] at hb
    have hr := ha.seq (Block.Eval.basic hb)
    rw [List.append_nil] at hr
    exact ⟨1+a+b,hr,by rw [Nat.add_right_comm]; exact combine_local tb ta⟩

theorem program (B : Bank ctx) (L : Lift.Solver) (ht : ∀ d hd, (T d hd).Correct)
    (c : ProjectedCaller ctx inner T) :
    (TableCaller.prepend B (restore B L ht c)).code =
      .seq (.basic (First.preamble ctx.slot B.start))
        (.seq c.code (.basic (Return.caller L ctx.slot B.start))) := rfl

end GI.Graph.FirstPlans.ProjectedCaller
