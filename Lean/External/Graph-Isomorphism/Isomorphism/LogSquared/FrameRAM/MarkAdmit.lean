module

public import Isomorphism.LogSquared.FrameRAM.MarkBook

@[expose] public section

/-! # Read the admissibility test from an ordered frame word -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Positions GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
open GI.LogSquared.FrameRAM.Marks

namespace Book
variable {l : ∀ i, List (a i).v.P.I} {b : ∀ i, (a i).Book (l i)}
    (x : ∀ i, (a i).axes.Frame) (hx : Word Γ (fun i => (b i).stamp (x i)))

include hx in
theorem Read.admit (h : Read Γ b) {t : α → ℕ} (u : Num Γ t) (m : ℕ) :
    Num Γ (fun i => bit ((a i).axes.allowed (t i) m (x i))) := by
  let n := fun i => (x i).1.length
  let v := fun i => (b i).vec
  let f := fun i => (b i).dual
  let k := fun i (j : Fin (n i)) => ((b i).pos ((x i).1.get j).1).val
  have w := Roster.halves (v := v) (f := f) (x := x) hx
  have hn : Num Γ n := (Roster.count w.1).congr fun _ => List.length_map _
  have hd := ((Roster.count w.2).congr fun _ => List.length_map _)
  have ht := hn.add hd
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have r : Num (Γ.bindFin n) (fun z => Roster.rank (v z.1) ((x z.1).1.get z.2)) := by
    apply ((w.1.liftFin n).field ((Num.finIndex Γ n).add (Num.const _ 1))).congr
    intro z
    have e := Roster.entry ((x z.1).1.map (Roster.rank (v z.1)))
      (z.2.cast (List.length_map _).symm)
    simpa only [Fin.val_cast,List.get_eq_getElem,List.getElem_map] using e
  have cap := (Num.const Γ 4).mul u
  have s := compareAll (m := k) hn (ht.sub cap)
    (h.vector inc (fun z => (x z.1).1.get z.2) r)
  apply (bit_and (atMost ht (cap.add (Num.const Γ m)))
    (bit_and (atMost hd cap) s)).congr
  intro i
  rw [shortest,← same_iff]
  simp only [same,k,ne_eq,Fin.val_inj,(b i).injective.eq_iff]
  rfl

end Book

end Node

end GI.LogSquared.FrameRAM
end
