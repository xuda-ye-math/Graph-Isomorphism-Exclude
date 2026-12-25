module

public import Isomorphism.SingleExponential.Tables.Dialogue
public import Isomorphism.First.Caller.Primitive.Rebase

@[expose] public section

/-!
# Synchronous raw requests on the graph port

Register 70 holds the saved transcript across a call. The remaining
workspace of the short-request solver is disjoint from that register.
The translation changes no instruction or request in the log.
-/

noncomputable section

namespace GI.SingleExponential.Table.Execution

open GI.RAM GI.Graph.FirstPlans GI.Graph.FirstPlans.Frame
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular

variable {k : ℕ} (x : Execution) (s : State) (hs : (localPort 40).prepared x.d s)

def environment (hs : (localPort 40).prepared x.d s) : Context 36 x.d where
  base := s.set 0 []
  degree := hs.2
  ports := by
    constructor
    · intro i hi
      by_cases h : i = 0
      · rw [h,State.set_here]
      rw [State.set_other _ h]
      exact hs.1 i (.inl (by omega))
    intro i hi
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1 i (.inr (by omega))

abbrev scheduleAt := schedule 36 x.d x.question x.reply
abbrev portAt (k : ℕ) := Resolve.rawPort k x.w x.h x.hf x.f

theorem channel (hk : 42 ≤ k) (q : x.Request) (u v : State)
    (h : x.scheduleAt.port (x.environment s hs) q u v) : x.portAt k q u v := by
  obtain ⟨w,rfl,rfl⟩ := h
  change x.portAt k q (((s.set 0 []).set 0 (x.question q)).set 70 w)
    (((s.set 0 []).set 0 (x.reply q)).set 70 w)
  simp only [State.set_set]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
  · rw [State.set_other _ (by decide : 27 ≠ 70),State.set_other _ (by decide : 27 ≠ 0)]
    exact hs.1 _ (.inl (by decide))
  · intro i hi
    rw [State.set_other _ (by omega : i ≠ 70),State.set_other _ (by omega : i ≠ 0)]
    exact hs.1 i (by omega)
  · exact hs.2
  · rfl
  rw [State.swap_set _ (by decide : 70 ≠ 0),State.set_set]

theorem synchronous (hk : 42 ≤ k) (hs : (localPort 40).prepared x.d s)
    {p : Block} {v : Bits} {l : List x.Request} {n : ℕ} (input : s.reg 0 = x.input)
    (run : Alternative.Candidate.Source.Eval x.scheduleAt p (slot x.input) (slot v) l n) :
    ∃ m, Block.Eval (x.portAt k) p s (s.set 0 v) m l ∧ m ≤ n := by
  obtain ⟨m,exec,cost⟩ := run.synchronous (x.environment s hs)
  have perm := Layers.Primitive.relabel_eval id (x.channel s hs hk) exec
  change Block.Eval _ _ ((s.set 0 []).set 0 x.input) ((s.set 0 []).set 0 v) m _ at perm
  rw [List.map_id,State.set_set,State.set_set,State.set_eq _ input] at perm
  exact ⟨m,perm,by omega⟩

end GI.SingleExponential.Table.Execution
