module

public import GIMachine.Quartic.Solvable.Selection.Result

@[expose] public section

/-!
# Uniform selection from a self-contained frame record

A single input stores only the visible prime, permutation degree, probe
count, generator list, spanning vectors and action matrices. The
decomposition clock is computed from the degree.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open First.Labels

structure Request where
  base : Frame
  positive : 0 < base.N.dimension

namespace Request

def input (q : Request) :=
  let B := q.base
  Codec.nat.put B.p ++ (Codec.nat.put B.n ++ (Codec.nat.put B.N.coords.tests.length ++
    pair (B.groupWord B.N.gens) (pair (B.rows B.N.coords.gens) B.matrices)))

def output (q : Request) :=
  q.base.decision ((Dispatch.effective q.base.p q.base.P).choose q.base.N q.positive)

theorem read {e : α → Request} (h : Word Γ (fun i => (e i).input)) :
    Data Γ (fun i => (e i).base) := by
  obtain ⟨hp,hr⟩ := readNat h
  obtain ⟨hn,ht⟩ := readNat hr
  obtain ⟨hw,hu⟩ := readNat ht
  obtain ⟨hg,hs⟩ := readPair hu
  obtain ⟨hb,ha⟩ := readPair hs
  exact ⟨hp,hn,hw,hg,hb,ha⟩

theorem transform (av : Multiplicative.Available) (ins : Inspect.Available) :
    Transform input output := by
  intro α Γ e h
  exact (read h).selectWith av ins (fun i => (e i).positive)

theorem program (av : Multiplicative.Available) (ins : Inspect.Available) :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (q : Request) (s : State), high k s →
      RunsTo (P k) (s.set 0 q.input) (s.set 0 q.output) (A * (q.input.length + 1) ^ b) :=
  Transform.program (transform av ins)

end Request

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
