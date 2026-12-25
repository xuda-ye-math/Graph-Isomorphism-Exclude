module

public import Isomorphism.LogSquared.CoordinateRAM.PointReachedWords

@[expose] public section

/-! # Collapse three successive choices to one reachable section with visible inputs -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    (u : ∀ i, Stored (d i)) (l : ∀ i, Reached (d i))

structure Visible (Γ : Formula.Context α) : Prop where
  move : Scan.Table Γ (fun i => (x i).faithfulAction (l i).t)
  gens : PermList Γ (fun i => ((x i).initialList (d i).layout.slots).map (x i).stabilizerAction)
  left : LightMask Γ x (fun i => (l i).k.val)
  right : LightMask Γ x (fun i => (l i).j.val)
  branch : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (l i).q)

def ReadsParts (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, Reached (d (e i)), Visible a Δ → Parts (fun i => u (e i)) a Δ

set_option maxHeartbeats 750000 in
theorem sections (h : Lengths Γ x) (cap : JobTape.HasRoom Γ x)
    (read : ReadsParts u Γ) : ReadsSections u Γ := by
  intro β Δ e inc t ht gt g
  obtain ⟨n,hn,hb⟩ := cap
  apply sectionsOfProposals (x := fun i => x (e i)) (fun i => (u (e i)).model)
    (fun i => (d (e i)).layout) (fun i => (u (e i)).left) (fun i => (u (e i)).right)
    (fun i => (u (e i)).src) t (h.pull inc) ⟨_,hn.weaken inc,fun i => hb (e i)⟩
  intro δ Θ f step k j hk hj γ Ξ w last q hq word
  have a : Inclusion Δ Ξ (f ∘ w) :=
    ⟨last.port ∘ step.port,fun k i => (last.value (step.port k) i).trans (step.value k (w i))⟩
  have b : Inclusion Γ Ξ (e ∘ f ∘ w) :=
    ⟨a.port ∘ inc.port,fun k i => (a.value (inc.port k) i).trans (inc.value k (f (w i)))⟩
  let p : ∀ i, Reached (d (e (f (w i)))) :=
    fun i => ⟨t (f (w i)),ht (f (w i)),k (w i),j (w i),q i,hq i⟩
  have s : Visible p Ξ := ⟨Word.weaken gt a,Word.weaken g a,
    hk.pull w last.port last.value,hj.pull w last.port last.value,word⟩
  exact projected (fun i => u (e (f (w i)))) p (h.pull b) word (read b p s)

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
