module

public import Isomorphism.LogSquared.Feedback.Price

@[expose] public section

/-!
# Closing an adaptive bit computation

A single program works for the whole family. The conditions on the
child program are imposed only at actual calls. All running times use
the outer size and degree, including the initialization from a bare
degree header.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.CoreRAM

universe u
variable {ι : Type u} {N : ι → ℕ} {X : ι → Deck} {k : ℕ}

def Implements (k : ℕ) (N d : ι → ℕ) (u v : ι → Bits) : Prop :=
  ∃ (P : Program) (a b : ℕ), ∀ i,
    Charge P k (u i) (v i) (LogSquaredBudget a b (N i) (d i))

theorem install {ok : Deck → Prop} (visible : Deck.Available ok)
    (valid : ∀ i, ok (X i))
    (raw : Paid N (degree X) (fun i => (X i).body.length))
    (log : Paid N (degree X) (fun i => (tape (X i).log).length))
    {child : Program} {n : ι → ℕ} (priced : Paid N (degree X) n)
    (children : ∀ i, (X i).children child k (n i)) :
    Implements k N (degree X) (fun i => header (X i).d (X i).body)
      (fun i => (X i).answer) := by
  obtain ⟨M⟩ := machine ok k visible
  obtain ⟨p,a,b,start⟩ := Deck.start
  obtain ⟨e,f,h⟩ := M.price_bound (space_bound raw log) priced (raw.change_size a b)
  refine ⟨M.run child (p k),e,f,?_⟩
  intro i s hs clean
  have run := M.run_charge (valid i) (children i)
    (init := p k) (t := LogSquaredBudget a b (X i).body.length (X i).d)
    (fun st ht c => start k (X i) st ht c.1 c.2.1 c.2.2) s hs clean
  exact run.mono (h i)

end GI.LogSquared.Feedback
end
