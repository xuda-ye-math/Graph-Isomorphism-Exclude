module

public import Isomorphism.LogSquared.FrameRAM.LocalFlatAdvance
public import Isomorphism.SingleExponential.Auxiliary.Double.Series

@[expose] public section

/-! # Writing a table by row and recovering an entry by rank -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.RAM.Auxiliary.SingleExponential.Double
namespace Tape

def store {X : Type} (l : CoverTable X) (f : X → Bits) :=
  series (fun i => f (l.rows.get i))

theorem length {X : Type} (l : CoverTable X) (f : X → Bits) {N t k : ℕ} (h : 2 ≤ N)
    (n : l.rows.length ≤ N^t) (s : ∀ x, (f x).length ≤ N^k) :
    (store l f).length ≤ N^(t+(k+2)+1) :=
  Size.sequence h _ n (fun j => s (l.rows.get j))

variable {X : α → Type} {l : ∀ i, CoverTable (X i)} {c : ∀ i, X i → Bits}

theorem tabulate (l : ∀ i, CoverTable (X i)) (c : ∀ i, X i → Bits)
    (n : Num Γ (fun i => (l i).rows.length))
    (h : Word (Γ.bindFin fun i => (l i).rows.length)
      (fun z => c z.1 ((l z.1).rows.get z.2))) :
    Word Γ (fun i => store (l i) (c i)) :=
  series_word n h

theorem read (w : Word Γ (fun i => store (l i) (c i))) (x : ∀ i, X i)
    (hx : Num Γ (fun i => Roster.rank (l i) (x i))) :
    Word Γ (fun i => c i (x i)) :=
  (series_get (f := fun i j => c i ((l i).rows.get j)) w
    (fun i => Roster.position (l i) (x i)) hx).congr fun i =>
      congrArg (c i) (Roster.retrieve (l i) (x i))

end Tape
end Local

end Node

end GI.LogSquared.FrameRAM
end
