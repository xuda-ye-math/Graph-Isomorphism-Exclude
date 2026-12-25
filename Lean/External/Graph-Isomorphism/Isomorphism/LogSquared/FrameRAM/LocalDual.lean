module

public import Isomorphism.LogSquared.FrameRAM.LocalTests

@[expose] public section

/-! # Incidence suffices to compute the full test for a fixed form -/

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
variable {a : α → Space} {x y z : ∀ i, (a i).V} {g h : ∀ i, (a i).G}
variable {f : ∀ i, (a i).DualList}
namespace Paired
variable (d : Paired Γ f)
include d

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Paired Δ (a := a ∘ e) (fun i => f (e i)) := by
  refine ⟨d.toRead.pull inc,d.length.weaken inc,?_⟩
  intro γ Ξ t w
  exact d.vanishes (e := e ∘ t) ⟨w.port ∘ inc.port,fun j i =>
    (w.value (inc.port j) i).trans (inc.value j (t i))⟩

theorem lift (n : α → ℕ) :
    Paired (Γ.bindFin n) (a := fun z => a z.1) (fun z => f z.1) :=
  d.pull (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem fixed (t : ∀ i, (a i).Forms) (ht : Num Γ (fun i => Roster.rank (f i) (t i)))
    (hg : Label Γ g) :
    Num Γ (fun i => bit (((a i).act (g i)).toLinearMap.dualMap (t i) = t i)) := by
  let n := fun i => (a i).degree
  let v := fun z : Σ i, Fin (n i) => (a z.1).vectors.rows.get z.2
  let p := fun i (u : (a i).V) => t i ((a i).act (g i) u - u) = 0
  have hv := numbered (Γ := Γ) (fun i => (a i).vectors)
  have h := d.toRead.lift n
  have r := h.sub (h.move (g := fun z => g z.1) (x := v) (hg.liftFin n) hv) hv
  apply (every (fun i => (a i).vectors) d.degree p
    (d.vanishes (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
      (fun z => (a z.1).act (g z.1) (v z) - v z) r (fun z => t z.1) (ht.liftFin n))).congr
  intro i
  apply congrArg bit
  apply propext
  simp only [p,map_sub,sub_eq_zero]
  exact ⟨fun w => LinearMap.ext w,fun w => DFunLike.congr_fun w⟩

end Paired
end Local

end Node

end GI.LogSquared.FrameRAM
end
