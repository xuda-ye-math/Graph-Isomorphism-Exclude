module

public import Isomorphism.LogSquared.FrameRAM.LocalGridFamily

@[expose] public section

/-! # Joining lists of actions whose group and module types may vary -/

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

theorem byTable {a b : α → Tables} (h : Seen Γ a) (e : ∀ i, a i = b i) : Seen Γ b :=
  readDeck ((showDeck h).congr fun i => congrArg deck (e i))

theorem concat {x y : α → List Tables} (h : ListRead Γ x) (k : ListRead Γ y) :
    ListRead Γ (fun i => x i ++ y i) := by
  refine ⟨(h.count.add k.count).congr (fun _ => List.length_append.symm),?_⟩
  intro β Δ e inc j hj
  let P := fun i => (j i).val < (x (e i)).length
  have hp : Num Δ (fun i => bit (P i)) := by
    apply (hj.iteLt (h.count.weaken inc) (Num.const _ 1) (Num.const _ 0)).congr
    intro i
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  apply readDeck
  apply cases_word hp
  · let l := @Subtype.val β P
    have a : Inclusion Γ (Δ.reindex l) (e ∘ l) := ⟨inc.port,fun j i => inc.value j i.val⟩
    let t : ∀ i : {i // P i}, Fin (x (e i.val)).length := fun i => ⟨(j i.val).val,i.property⟩
    apply (showDeck (h.atIndex a t (hj.reindex l))).congr
    intro i
    exact congrArg deck (List.getElem_append_left (as := x (e i.val)) (bs := y (e i.val))
      (i := (j i.val).val) i.property).symm
  let l := @Subtype.val β (fun i => ¬P i)
  have a : Inclusion Γ (Δ.reindex l) (e ∘ l) := ⟨inc.port,fun j i => inc.value j i.val⟩
  let t : ∀ i : {i // ¬P i}, Fin (y (e i.val)).length := fun i =>
    ⟨(j i.val).val - (x (e i.val)).length,by
      have u := (j i.val).isLt.trans_le List.length_append.le
      have v : (x (e i.val)).length ≤ _ := Nat.le_of_not_lt i.property
      omega⟩
  apply (showDeck (k.atIndex a t ((hj.sub (h.count.weaken inc)).reindex l))).congr
  intro i
  exact congrArg deck (List.getElem_append_right (as := x (e i.val)) (bs := y (e i.val))
    (i := (j i.val).val) (Nat.le_of_not_lt i.property)).symm
end Tape
end Local

end Node

end GI.LogSquared.FrameRAM
end
