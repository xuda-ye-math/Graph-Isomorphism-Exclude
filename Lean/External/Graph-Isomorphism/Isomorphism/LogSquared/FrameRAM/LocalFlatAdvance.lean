module

public import Isomorphism.LogSquared.FrameRAM.LocalFlatSelect

@[expose] public section

/-! # Selecting the next invariant piece and a complement -/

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

structure Tracking (Γ : Formula.Context α) {a : α → Space} {ρ : ∀ i, (a i).Motion}
    {p : α → ℕ} (s : ∀ i, Flag.Track (ρ i) (p i)) : Prop where
  head : Known Γ (a := a) (fun i => (s i).A)
  action : MotionRead Γ (a := a) (fun i => (s i).act)

namespace Tracking
variable (d : Read Γ a) (z : Indexed Γ (a := a) t) (w : Tracking Γ (a := a) s)
include d z w

theorem added : Known Γ (a := a) (fun i => (t i).added (s i)) := by
  let n := fun i => (t i).n
  have k : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply z.choose (fun i => (s i).Accept) (fun i => (s i).exists_accept)
  have h := d.lift n
  have l := w.head.lift n
  exact either ((z.pull k).piece h (w.action.pull k) l z.columns)
    (bit_and (l.full h) (z.columns.zero h))

theorem nextHead : Known Γ (a := a) (fun i => (t i).nextHead (s i)) :=
  w.head.sup d (w.added d z)

theorem rest : Known Γ (a := a) (fun i => (t i).rest (s i)) := by
  let n := fun i => (t i).n
  exact z.choose (fun i => IsCompl ((t i).nextHead (s i))) (fun _ => exists_isCompl _)
    (((w.nextHead d z).lift n).complement (d.lift n) z.columns)

variable [∀ i, Fact (p i).Prime] [∀ i, CharP (a i).F (p i)]
theorem advance : Tracking Γ (a := a) (ρ := ρ) (p := p) (fun i => (t i).next (s i)) :=
  ⟨w.nextHead d z,w.action.split d (w.nextHead d z) (w.rest d z)
    (fun i => (t i).valid _ (exists_isCompl _))
    (fun i => Flag.Track.stable_add ((t i).valid _ (s i).exists_accept))⟩

end Tracking
end Local

end Node

end GI.LogSquared.FrameRAM
end
