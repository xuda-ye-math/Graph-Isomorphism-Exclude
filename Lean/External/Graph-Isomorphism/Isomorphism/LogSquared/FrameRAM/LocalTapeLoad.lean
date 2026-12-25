module

public import Isomorphism.LogSquared.FrameRAM.LocalTapeStore

@[expose] public section

/-! # Recovering membership and action from the state word -/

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

theorem maskRead (w : Word Γ (fun i => mask (b := a i) (U i))) : Known Γ U := by
  constructor
  intro β Δ e inc x hx
  exact read (l := fun i => (a (e i)).vectors)
    (c := fun i y => ones (bit (y ∈ U (e i)))) (w.weaken inc) x hx

theorem movesRead (w : Word Γ (fun i => moves (b := a i) (ρ i))) : MotionRead Γ ρ := by
  constructor
  intro β Δ e inc g hg x hx
  let k := fun (i : β) (b : (a (e i)).G) (y : (a (e i)).V) =>
    ones ((a (e i)).column (ρ (e i) b y))
  have r := read (l := fun i => (a (e i)).labels)
    (c := fun i b => store (a (e i)).vectors (k i b)) (w.weaken inc) g hg
  exact read (l := fun i => (a (e i)).vectors) (c := fun i => k i (g i)) r x hx

theorem load (w : Word Γ (fun i => word (b := a i) (s i))) :
    Tracking Γ (a := a) s := by
  obtain ⟨h,m⟩ := read_join (u := fun i => mask (b := a i) (s i).A)
    (v := fun i => moves (b := a i) (s i).act) w
  exact ⟨maskRead h,movesRead m⟩

end Tape
end Local

end Node

end GI.LogSquared.FrameRAM
end
