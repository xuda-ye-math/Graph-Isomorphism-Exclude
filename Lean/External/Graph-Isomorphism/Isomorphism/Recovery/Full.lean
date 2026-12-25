module

public import Isomorphism.Recovery.Install
public import Isomorphism.Recovery.Installed

@[expose] public section

/-!
# Single-exponential graph comparison with both full automorphism groups

Only the covering statement of classification is assumed. Both independent
self comparisons run even if there is no isomorphism between the inputs.
The outer program has one input word and returns all fields in register one.
-/

namespace GI

open RAM

theorem Recovery.zero_gap (s t : State) : First.Restrict.Shift.embed 0 s t = t := by
  unfold First.Restrict.Shift.embed
  congr 1
  funext j
  cases j <;> rfl

theorem Recovery.single_service_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), Recovery.Service p (fun n d => 2^(a*d)*(n+2)^b) := by
  obtain ⟨p,a,b,hp⟩ := Recovery.reusable_witness_of_cfsg h 0
  refine ⟨p,a,b,?_⟩
  intro n d G H r s hr hs hg hh
  obtain ⟨z,ok,run⟩ := hp n d G H r s hr hs hg hh
  have exec := run (State.initial [])
  rw [Recovery.zero_gap,Recovery.zero_gap] at exec
  exact ⟨z,ok,exec⟩

theorem single_exponential_full_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), ∀ n d (G H : SimpleGraph (Fin n)) w,
      DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
      FullAnswers p G H w (2^(a*d) * (n+2)^b) := by
  obtain ⟨_,_,_,service⟩ := Recovery.single_service_of_cfsg h
  exact service.single

end GI
