module

public import GIMachine.Graph.Recovery.Port

@[expose] public section

/-!
# One computed question, a clean call and a computed continuation
-/

namespace GI.RAM.Recovery
open Formula

variable {α : Type} {Γ : Context α} {q v f : α → Bits} {B : α → ℕ} {p : Program}

theorem Paid.invoke (query : Word Γ q)
    (call : ∀ a, RunsTo p (State.initial (q a)) (cleanOutput (v a)) (B a))
    (post : Word (Γ.adjoin v) f) : Paid Γ B f := by
  apply Paid.stage query
  intro L
  let M : Layout (Γ.adjoin v) := {
    reg := fun i => match i with | none => L.base+1 | some j => L.reg j
    dst := L.dst
    base := L.base+2
    below := by
      rintro (_ | i)
      · exact Nat.lt_succ_self _
      · exact (L.below i).trans (by omega)
    output := L.output.trans (by omega)
    apart := by
      rintro (_ | i)
      · exact (L.output.trans (Nat.lt_succ_self _)).ne'
      · exact L.apart i }
  obtain ⟨postcode,c,hc,write⟩ := post M
  let driver := Recovery.invoke L.base p
  refine ⟨.seq driver (.seq postcode (clear (L.base+1))),_,
    ((Poly.const 1).add Poly.input).add (((Poly.const 1).add hc).add
      (((Poly.const 2).mul Poly.input).add (Poly.const 1))), ?_⟩
  intro s a t ready cap mem _
  have hdst : L.dst < L.base+1 := L.output.trans (Nat.lt_succ_self _)
  have run := invoke_run ((call a).mono cap) (Nat.zero_lt_of_lt L.output) ready.free mem
  have len := Driver.register_length ((call a).mono cap) 1
  have hv : (v a).length ≤ t := by simpa [cleanOutput,State.initial] using len
  have hr : Ready M (s.set (L.base+1) (v a)) a t := by
    constructor
    · rintro (_ | j)
      · exact State.set_here ..
      · exact (State.set_other s ((L.below j).trans (Nat.lt_succ_self _)).ne _).trans
          (ready.read j)
    · rintro (_ | j)
      · exact hv
      · exact ready.bound j
    · intro j hj
      change L.base+2 ≤ j at hj
      rw [State.set_other _ (by omega : j ≠ L.base+1)]
      exact ready.free _ (by omega)
  have finish := write _ _ _ hr
  change RunsTo postcode _ ((s.set (L.base+1) (v a)).set L.dst
    (f a ++ (s.set (L.base+1) (v a)).reg L.dst)) _ at finish
  rw [State.set_other _ hdst.ne,State.swap_set _ hdst.ne'] at finish
  have wipe := clear_exec _ (L.base+1) (v a)
    (State.set_here (s.set L.dst (f a ++ s.reg L.dst)) _ _)
  rw [State.set_set,State.set_eq _ ((ready.dst _).free _ (Nat.le_succ _))] at wipe
  exact (run.seq (finish.seq wipe.within)).mono (by omega)

end GI.RAM.Recovery
