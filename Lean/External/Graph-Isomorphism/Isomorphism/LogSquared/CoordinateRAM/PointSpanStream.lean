module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanScan
public import GIMachine.Auxiliary.SingleExponential.Merge

@[expose] public section

/-! # Keep one shifted answer per heavy-core representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.FiniteAlgebra.Transport GI.RAM.Auxiliary.SingleExponential
open GI.Position.BudgetTest
namespace SpanJoin
variable {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (f : ∀ i, H i →* G i) (t : ∀ i, List (G i))
    (ans : ∀ i, G i → Option (GeneratorCoset (H i)))

def responses (i : α) := (t i).map fun g => GI.FiniteAlgebra.Dispatch.Result.shift (f i) g (ans i g)

def Reads (Γ : Formula.Context α) : Prop :=
  Word (Γ.bindFin fun i => (t i).length) (fun z =>
    Solvable.reply ((u z.1).comp (f z.1)) (ans z.1 ((t z.1).get z.2)))

theorem stream (hn : Num Γ n) (ht : PermList Γ (fun i => (t i).map (u i)))
    (hr : Reads u f t ans Γ) :
    Word Γ (fun i => Codec.nat.put (responses f t ans i).length ++
      (responses f t ans i).flatMap (Solvable.reply (u i))) := by
  let m := fun i => (t i).length
  let g := fun z : Σ i, Fin (m i) => (t z.1).get z.2
  have count := Atom.Probe.count (l := t) (f := fun i => u i) ht
  have tables := Atom.Probe.entries (l := t) (f := fun i => u i) ht hn
  have shifted := Solvable.shift (G := fun z : Σ i, Fin (m i) => G z.1)
    (H := fun z => H z.1) (fun z => u z.1) (fun z => f z.1) g
    (fun z => ans z.1 (g z)) (hn.liftFin m) tables hr
  have all := Restrict.flatMap_word (l := t)
    (f := fun i a => Solvable.reply (u i) (GI.FiniteAlgebra.Dispatch.Result.shift (f i) a (ans i a))) count shifted
  apply (count.put.append all).congr
  intro i
  simp only [responses,List.length_map,List.flatMap_map]

end SpanJoin

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
