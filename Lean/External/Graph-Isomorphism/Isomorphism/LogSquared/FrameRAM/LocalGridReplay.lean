module

public import Isomorphism.LogSquared.FrameRAM.LocalGridDeck

@[expose] public section

/-! # Recovering local arithmetic and dual tests from the displayed tables -/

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

set_option maxHeartbeats 500000 in
theorem readDeck {p : α → Tables} (w : Word Γ (fun i => deck (p i))) : Seen Γ p := by
  unfold deck at w
  obtain ⟨first,last⟩ := read_join w
  obtain ⟨sizes,op⟩ := read_join first
  obtain ⟨m,n⟩ := read_join sizes
  obtain ⟨k,mul⟩ := read_join op
  obtain ⟨linear,mixed⟩ := read_join last
  obtain ⟨add,same⟩ := read_join linear
  obtain ⟨action,zero⟩ := read_join mixed
  refine ⟨⟨m,n,?_,?_,?_,?_⟩,k,?_⟩
  · intro β Δ e inc x y z hx hy hz
    have r := lookup (s := fun i => (p (e i)).space.labels)
      (t := fun i => (p (e i)).space.labels)
      (f := fun i x y => (p (e i)).space.label (x*y))
      (mul.weaken inc) x y hx hy
    exact (bit_eq_num r hz).congr fun _ => congrArg bit (propext (Roster.rank_inj _).eq_iff)
  · intro β Δ e inc x y z hx hy hz
    have r := lookup (s := fun i => (p (e i)).space.vectors)
      (t := fun i => (p (e i)).space.vectors)
      (f := fun i x y => (p (e i)).space.column (x+y))
      (add.weaken inc) x y hx hy
    exact (bit_eq_num r hz).congr fun _ => congrArg bit (propext (Roster.rank_inj _).eq_iff)
  · intro β Δ e inc x y hx hy
    exact lookup (s := fun i => (p (e i)).space.vectors)
      (t := fun i => (p (e i)).space.vectors)
      (f := fun i x y => bit ((p (e i)).space.onLine x y))
      (same.weaken inc) x y hx hy
  · intro β Δ e inc x hx y z hy hz
    have r := lookup (s := fun i => (p (e i)).space.labels)
      (t := fun i => (p (e i)).space.vectors)
      (f := fun i x y => (p (e i)).space.column ((p (e i)).space.act x y))
      (action.weaken inc) x y hx hy
    exact (bit_eq_num r hz).congr fun _ => congrArg bit (propext (Roster.rank_inj _).eq_iff)
  · intro β Δ e inc x hx y hy
    exact lookup (s := fun i => (p (e i)).space.vectors)
      (t := fun i => (p (e i)).forms)
      (f := fun i x y => bit (y x = 0))
      (zero.weaken inc) x y hx hy
end Tape
end Local

end Node

end GI.LogSquared.FrameRAM
end
