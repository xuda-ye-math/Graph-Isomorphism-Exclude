module

public import Isomorphism.First.Caller.Orbit.Restriction
public import GIMachine.First.Restrict.Program

@[expose] public section

/-!
# The first-table orbit call

The same program family works at every degree and for every original
table. Only the row index and the encoded numbered table are passed to
the program. The running time includes preparing the shortened cells.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM

theorem unrestricted_program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (i : Fin (w.firstTable h hf).rows) (s : State),
      First.high k s →
      RunsTo (P k) (s.set 0 (query w h hf i))
        (s.set 0 (unrestricted w h hf i).encode) (A*((bits w h hf).length+2)^b) := by
  obtain ⟨P,A,b,run⟩ := First.Restrict.raw_program
  exact ⟨P,A,b,fun k _ w h hf => run k (w.firstBase h hf) (w.firstTable h hf)⟩

theorem compressed_program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (i : Fin (w.firstTable h hf).rows) (s : State),
      First.high k s →
      RunsTo (P k) (s.set 0 (query w h hf i))
        (s.set 0 (compressed w h hf i).encode) (A*((bits w h hf).length+2)^b) := by
  obtain ⟨P,A,b,run⟩ := First.Restrict.short_program
  exact ⟨P,A,b,fun k _ w h hf => run k (w.firstBase h hf) (w.firstTable h hf)⟩

theorem restriction_exists : Nonempty Restriction := by
  obtain ⟨P,A,b,run⟩ := compressed_program
  exact ⟨P,fun _ => A,b,fun k _ w h hf i s _ => run k w h hf i s⟩

noncomputable def restriction : Restriction := Classical.choice restriction_exists

end GI.Graph.FirstPlans.Frame.Orbits
