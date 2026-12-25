module

public import Isomorphism.LogSquared.TupleRAM.Path
public import Isomorphism.LogSquared.MatchRAM.Model
public import Isomorphism.LogSquared.RelativeRAM.Class.Tagged

@[expose] public section

/-! # From computed image columns to the ladder required by the coset machine -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

open MatchPlay RelativeCosetPlay RelativePowerPlay

abbrev target (t : Tag) := listed t.localGroup (embed t) (RelativeClassPlay.inject t)

variable {t : α → Tag} {φ : ∀ i, (q i).d.G →* (target (t i)).G}
    (s : Screen Γ t) (w : Mapped Γ q (fun i => target (t i)) φ)

structure Shape (p : Quest) (z : Tag) (f : p.d.G →* (target z).G) : Prop where
  leaf : z.S.refinement.last.group = (last p.τ p.i p.σ p.chosen).group.map f
  path : Path p (target z) f (Ladder.steps z)

variable (u : ∀ i, Shape (q i) (t i) (φ i))
include s w u

theorem terminal : Readable Γ (fun i => leaf (t i)) := by
  refine ⟨s.size,s.sublist,?_⟩
  intro β Δ e inc y hy
  have h := w.pull inc
  apply (h.mem h.tests.leaf (y := y) hy).congr
  intro i
  change _ = bit (y i ∈ (t (e i)).S.refinement.last.group)
  rw [(u (e i)).leaf]
  rfl

theorem ladder : Ladder.Access Γ t := by
  let n := fun i => (Ladder.steps (t i)).length
  have d := depth w (fun i => (u i).path)
  have r := s.size.liftFin n
  have l := s.sublist.liftFin n
  refine ⟨d,⟨r,l,?_⟩,⟨r,l,?_⟩⟩
  · intro β Δ e inc y hy
    exact (endpoints ((w.lift n).pull inc) (fun i => (u (e i).1).path)
      (fun i => (e i).2) ((Num.finIndex Γ n).weaken inc) (y := y) hy).1
  intro β Δ e inc y hy
  exact (endpoints ((w.lift n).pull inc) (fun i => (u (e i).1).path)
    (fun i => (e i).2) ((Num.finIndex Γ n).weaken inc) (y := y) hy).2

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
