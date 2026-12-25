module

public import Isomorphism.LogSquared.FrameRAM.LocalTapeLoad
public import Isomorphism.LogSquared.FrameRAM.LocalTapeSize

@[expose] public section

/-! # Executing all splits with a fixed program independent of the rank -/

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

variable [hP : ∀ i, Fact (p i).Prime] [hF : ∀ i, CharP (a i).F (p i)]
variable (d : Read Γ a) (z : Indexed Γ (a := a) t) (m : MotionRead Γ ρ)
include d z m

theorem execute : Word Γ (fun i => word (b := a i) ((t i).last (ρ i) (p i))) := by
  let v := fun i n => word (b := a i) ((t i).run (ρ i) (p i) n)
  have h : Tracking Γ (a := a) (ρ := ρ) (p := p)
      (fun i => Flag.beginAt (ρ i) (p i)) :=
    ⟨Known.bot d,m⟩
  refine Word.iterate (v := v) (save d h) d.dim ?_ (roomNum d) (fun _ _ _ => fits _)
  let e := @Prod.fst α ℕ
  let Δ := (Γ.reindex e).adjoin (fun b => v b.1 b.2)
  have inc : Inclusion Γ Δ e := ⟨some,fun _ _ => rfl⟩
  let s := fun b : α × ℕ => (t b.1).run (ρ b.1) (p b.1) b.2
  have w : Tracking Δ (a := a ∘ e) (ρ := fun b => ρ b.1) (p := p ∘ e) s :=
    load (Word.input Δ none)
  let _ : ∀ b, Fact ((p ∘ e) b).Prime := fun b => hP (e b)
  let _ : ∀ b, CharP ((a ∘ e) b).F ((p ∘ e) b) := fun b => hF (e b)
  exact save (d.pull inc) (w.advance (d.pull inc) (z.pull inc))

theorem result : MotionRead Γ (a := a) (fun i => ((t i).result (ρ i) (p i)).τ) :=
  (load (a := a) (s := fun i => (t i).last (ρ i) (p i)) (execute d z m)).action

end Tape
end Local

end Node

end GI.LogSquared.FrameRAM
end
