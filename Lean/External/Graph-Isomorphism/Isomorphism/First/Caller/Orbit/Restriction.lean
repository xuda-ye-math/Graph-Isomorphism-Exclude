module

public import Isomorphism.First.Caller.Orbit.Interface
public import GIMachine.First.Layout

@[expose] public section

/-!
# Exact input of a single orbit hierarchy

The roster uses its original traversal order. Shortening affects only
the generator lists in present cells and leaves each representative
and every column unchanged.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM GI.Tables

variable {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (i : Fin (w.firstTable h hf).rows)

def orbitTable := (w.firstTable h hf).orbit (w.firstBase h hf) i

def unrestricted := (orbitTable w h hf i).packet (w.firstBase h hf)

def compressed : Tables.Packet :=
  let t := orbitTable w h hf i
  let R := w.firstBase h hf
  ⟨w.p,t.rows,(t.packet R).body.1,fun a b =>
    (Tree.compress R t.cell a b).map (GeneratorCoset.project R.action)⟩

def query := Codec.nat.put i.val ++ bits w h hf

structure Restriction where
  program : ℕ → Program
  A : ℕ → ℕ
  b : ℕ
  run : ∀ k {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (i : Fin (w.firstTable h hf).rows) (s : State),
    First.low s → First.high k s →
    RunsTo (program k) (s.set 0 (query w h hf i))
      (s.set 0 (compressed w h hf i).encode)
      (A k * ((bits w h hf).length+2)^b)

end GI.Graph.FirstPlans.Frame.Orbits
