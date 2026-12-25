module

public import Isomorphism.LogSquared.FrameRAM.LocalTape

@[expose] public section

/-! # The head mask and the full table of the current action -/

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
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
variable {t : ∀ i, Flag.Index (a i).F (a i).V} {f : ∀ i, (a i).DualList}
open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)
open GI.LogSquared.Wide.Wire
variable {p : α → ℕ} {s : ∀ i, Flag.Track (ρ i) (p i)}
open GI.RAM.Auxiliary.SingleExponential.Double
namespace Tape

variable {b : Space}

def mask {b : Space} (U : b.Flat) :=
  store b.vectors (fun x => ones (bit (x ∈ U)))

def moves {b : Space} (k : b.Motion) :=
  store b.labels (fun g => store b.vectors (fun x => ones (b.column (k g x))))

def word {b : Space} {k : b.Motion} {q : ℕ} (h : Flag.Track k q) :=
  join (mask (b := b) h.A) (moves (b := b) h.act)

theorem maskWrite (d : Read Γ a) (u : Known Γ U) :
    Word Γ (fun i => mask (b := a i) (U i)) := by
  let n := fun i => (a i).degree
  exact tabulate (fun i => (a i).vectors) (fun i x => ones (bit (x ∈ U i))) d.degree
    (u.mem (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩ _ (numbered _)).ones

theorem movesWrite (d : Read Γ a) (k : MotionRead Γ ρ) :
    Word Γ (fun i => moves (b := a i) (ρ i)) := by
  let n := fun i => (a i).order
  let l := fun z : Σ i, Fin (n i) => (a z.1).degree
  let g := fun z : Σ i, Fin (n i) => (a z.1).labels.rows.get z.2
  have j : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have f : Inclusion (Γ.bindFin n) ((Γ.bindFin n).bindFin l) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hg := numbered (Γ := Γ) (fun i => (a i).labels)
  apply tabulate (fun i => (a i).labels) _ d.order
  apply tabulate (Γ := Γ.bindFin n) (fun z => (a z.1).vectors) _ (d.lift n).degree
  exact (k.move (Loaded.extend j f) (fun z => g z.1) (hg.liftFin l) _ (numbered _)).ones

theorem save (d : Read Γ a) (y : Tracking Γ (a := a) s) :
    Word Γ (fun i => word (b := a i) (s i)) :=
  join_word (maskWrite d y.head) (movesWrite d y.action)

end Tape
end Local

end Node

end GI.LogSquared.FrameRAM
end
