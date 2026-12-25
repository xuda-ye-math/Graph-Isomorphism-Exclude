module

public import GIE.Machine.Reserve

@[expose] public section

/-! # Calling a verified block at arbitrary depth with no change of price -/

noncomputable section
namespace GIE.Machine

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels GI.LogSquared.Feedback

namespace Reserve

variable (k : ℕ) (base : State)

theorem continuation {z : Config} {s t : State} {n m : ℕ} {l : List Program}
    (h : Halts z n s) (tail : Halts ⟨l,put k base s⟩ m t) :
    Halts (config k base l z) (n+m) t := by
  induction h with
  | done => simpa [config] using tail
  | @next p r u v c n cfg move _ ih =>
    rw [Nat.add_assoc]
    exact .next ((step_eq k base u p r l).trans (by rw [move])) (ih tail)

theorem execute {s t : State} {p : Program} {n : ℕ} (h : RunsTo p s t n) :
    RunsTo (program k p) (put k base s) (put k base t) n := by
  obtain ⟨j,h,e⟩ := h
  exact ⟨j,fun _ _ _ tail => continuation k base h.halts tail,e⟩

theorem charge {n b : ℕ} {x y : Bits} {p : Program} (h : Charge p b x y n) :
    Charge (program k p) k x y n := by
  intro s hs hc
  have v : high b (view k s) := by
    intro i hi
    change s.reg (address k i) = []
    apply hs
    rw [address,ite_eq_right (by omega)]
    omega
  have a := execute k s (h _ v hc)
  rw [set,set,recover] at a
  exact a

end Reserve

theorem Routine.reserve {ι : Type*} {b : ℕ} {x y : ι → Bits} {d : ι → ℕ}
    (h : Routine b d x y) (k : ℕ) : Routine k d x y := by
  obtain ⟨p,a,c,r⟩ := h
  exact ⟨Reserve.program k p,a,c,fun i => Reserve.charge k (r i)⟩

end GIE.Machine
