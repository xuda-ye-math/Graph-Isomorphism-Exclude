module

public import Isomorphism.First.Quartic.Terminal.Tabulate
public import Isomorphism.First.Quartic.Terminal.Grid

@[expose] public section

/-!
# Tables of independent dialogues

A single traversal can produce a vector of cells or the merged cell
representing all of them. The input supplies the vector length and, when
a merge is performed, the encoding degree.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula GI.Tables

universe v

variable {ι : Type v}

namespace Run

variable {B : ι → Base} {x y z : ι → Bits} {l : ∀ i, List (B i).Request}

theorem prepend (h : Run B x y l) (hz : Transform x z) :
    Run B x (fun i => z i ++ y i) l := by
  refine ((h.withSuffix z).after (x := x) ?_).before ?_
  · intro α Γ e hw
    exact writePair (hz e hw) hw
  · intro α Γ e hw
    exact (readPair hw).1.append (readPair hw).2

variable (m : ι → ℕ) (src : ι → Bits) (out : ∀ i, Fin (m i) → Bits)
    (log : ∀ i, Fin (m i) → List (B i).Request)

theorem array (hm : Transform src (fun i => Codec.nat.put (m i)))
    (each : Run (fun a : Σ i, Fin (m i) => B a.1)
      (fun a => Codec.nat.put a.2.val ++ src a.1)
      (fun a => out a.1 a.2) (fun a => log a.1 a.2)) :
    Run B src (fun i => Codec.nat.put (m i) ++ (List.finRange (m i)).flatMap (out i))
      (fun i => (List.finRange (m i)).flatMap (log i)) := by
  apply prepend _ hm
  apply (tabulate m src out log each).after
  intro α Γ e hw
  exact (hm e hw).append hw

end Run

namespace Terminal

variable (D : ι → Domain) {m : ι → ℕ}
    (call : ∀ i, Fin (m i) → (D i).B.Cmd (Answer (D i).H)) (src : ι → Bits)

theorem collect (hp : Transform src (fun i => Codec.nat.put (D i).B.p))
    (hm : Transform src (fun i => Codec.nat.put (m i)))
    (each : Run (fun a : Σ i, Fin (m i) => (D a.1).B)
      (fun a => Codec.nat.put a.2.val ++ src a.1)
      (fun a => (D a.1).wire ((call a.1 a.2).run (D a.1).B.f))
      (fun a => (call a.1 a.2).requests (D a.1).B.f)) :
    Run (fun i => (D i).B) src
      (fun i => (D i).wire (((D i).S.gather (call i)).run (D i).B.f))
      (fun i => ((D i).S.gather (call i)).requests (D i).B.f) := by
  apply gather D call src
  exact (Run.array m src (fun i j => (D i).wire ((call i j).run (D i).B.f))
    (fun i j => (call i j).requests (D i).B.f) hm each).prepend hp

end Terminal

end GI.Graph.FirstPlans.Frame.Layers.Active
