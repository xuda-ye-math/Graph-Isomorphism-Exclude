module

public import Isomorphism.LogSquared.FrameRAM.SummandImageScan

@[expose] public section

/-! # Compute indices, products and inverse images of the perfect lifts -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Fibre
namespace Read
variable {w : α → Task} (h : Read Γ w)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Read Δ (fun i => w (e i)) := by
  refine ⟨h.degree.weaken inc,Word.pull h.lifts e inc.port inc.value,?_⟩
  intro γ Θ r j hj
  exact h.eq Θ (e ∘ r) (j ∘ inc.port)
    (fun a i => (hj _ i).trans (inc.value a _))

theorem extend (n : α → ℕ) : Read (Γ.bindFin n) (fun z => w z.1) :=
  h.pull ⟨some,fun _ _ => rfl⟩

theorem count : Num Γ (fun i => (w i).display.n) :=
  h.lifts.count.congr fun _ => (List.length_map _).trans (List.length_map _).symm

theorem entry (k : ∀ i, Fin (w i).display.n) (hk : Num Γ (fun i => (k i).val)) :
    Scan.Table Γ (fun i => (w i).u ((w i).entry (k i))) :=
  Atom.Probe.get (f := fun i => (w i).u) (l := fun i => (w i).lifts)
    h.lifts h.degree (i := fun i => (k i).cast (List.length_map (w i).map)) hk

variable {x y : ∀ i, (w i).H}

theorem same (hx : Scan.Table Γ (fun i => (w i).u (x i)))
    (hy : Scan.Table Γ (fun i => (w i).u (y i))) :
    Num Γ (fun i => bit ((w i).map (x i) = (w i).map (y i))) := by
  apply (h.eq Γ id id (fun _ _ => rfl) x y hx hy).congr
  intro i
  dsimp only [id]
  rw [Task.one,Task.one]

theorem locate (hx : Scan.Table Γ (fun i => (w i).u (x i))) :
    Num Γ (fun i => ((w i).display.rank ((w i).map (x i))).val) := by
  let n := fun i => (w i).display.n
  let he := h.extend n
  exact firstFin (p := fun i k => (w i).map ((w i).entry k) = (w i).map (x i)) h.count
    (he.same (x := fun z => (w z.1).entry z.2) (y := fun z => x z.1)
      (he.entry (fun z => z.2) (Num.finIndex _ _)) (hx.liftFin n))
    (fun i => (w i).display.rank ((w i).map (x i))) (fun i => (w i).section_eq _)
    (fun i k lt eq => lt.ne (congrArg Fin.val (((w i).rank_entry k).symm.trans
      (congrArg (w i).display.rank eq))))

end Read
end Fibre

end Summand

end Node

end GI.LogSquared.FrameRAM
end
