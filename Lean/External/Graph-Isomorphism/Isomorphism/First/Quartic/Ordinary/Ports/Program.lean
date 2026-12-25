module

public import Isomorphism.First.Quartic.Ordinary.Ports.Cases

@[expose] public section

/-!
# Ordinary replay programs on the original ports

The two probes share the ordinary startup routine. The positive
return consumes the wire reply in register one. All three finish
with the answer in register zero and the degree still installed.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine.Primitives

open GI.Faithful GI.Faithful.Ordinary

variable (p : Primitives) (k : ℕ)

def first (e : ℕ) : Linear.Attempt k e where
  code := (Adapter.probe p k e).code
  A := (Adapter.probe p k e).A
  b := (Adapter.probe p k e).b
  run := by
    intro d hd j _ s hs hreg
    let x : Sample := ⟨d,hd,j⟩
    exact (Adapter.probe p k e).single x _ (Startup.try_le x e) s hs hreg

def test (e : ℕ) : Linear.QuotientData k e Entry where
  code := (Adapter.candidate p k).code
  A := (Adapter.candidate p k).A
  b := (Adapter.candidate p k).b
  run := by
    intro d hd j F _ hE _ _ s hs hreg
    let i : Adapter.FrameInput := ⟨⟨d,hd,j⟩,F,hE⟩
    exact (Adapter.candidate p k).single i _ (Startup.actual_le i.x e F 0) s hs hreg

def finish (c : Rules) (e : ℕ) : Linear.Positive k c e Entry where
  code := (Adapter.process p k e).code
  A := (Adapter.process p k e).A
  b := (Adapter.process p k e).b
  run := by
    intro d hd j F _ hE _ _ _ y _ hy s hs hreg
    let i : Adapter.Return := ⟨⟨⟨d,hd,j⟩,F,hE⟩,⟨y,hy⟩⟩
    exact (Adapter.process p k e).run i _ (Adapter.process_le i e) s hs hreg

end GI.Quartic.Large.Linear.Engine.Primitives
