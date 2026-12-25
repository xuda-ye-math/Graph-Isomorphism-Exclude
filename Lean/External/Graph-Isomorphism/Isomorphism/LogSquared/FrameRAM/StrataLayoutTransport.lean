module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutRead

@[expose] public section

/-! # Stable access to the two ordered families -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
variable {α : Type} {Γ : Formula.Context α} {p r : α → ℕ}

section
variable {a : ∀ i, Front (p i) (r i)} {s : ∀ i, Rear (p i) (r i)}

theorem Front.Read.pull (h : Front.Read Γ a)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (k : Inclusion Γ Δ e) :
    Front.Read Δ (fun i => a (e i)) := by
  refine ⟨h.count.weaken k,?_,h.names.pull k,h.tests.pull k,?_,?_⟩
  · intro γ Ω f t
    exact h.access (e := e ∘ f) ⟨t.port ∘ k.port,fun j i =>
      (t.value (k.port j) i).trans (k.value j (f i))⟩
  · intro γ Ω f t
    exact h.vector (e := e ∘ f) ⟨t.port ∘ k.port,fun j i =>
      (t.value (k.port j) i).trans (k.value j (f i))⟩
  · intro γ Ω f t
    exact h.form (e := e ∘ f) ⟨t.port ∘ k.port,fun j i =>
      (t.value (k.port j) i).trans (k.value j (f i))⟩

theorem Rear.Read.pull (h : Rear.Read Γ s)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (k : Inclusion Γ Δ e) :
    Rear.Read Δ (fun i => s (e i)) := by
  refine ⟨h.count.weaken k,?_⟩
  intro γ Ω f t
  exact h.access (e := e ∘ f) ⟨t.port ∘ k.port,fun j i =>
    (t.value (k.port j) i).trans (k.value j (f i))⟩

theorem Rear.Read.pool (h : Rear.Read Γ s) : ListRead Γ (fun i => (s i).pool) := by
  refine ⟨h.count.congr fun i => (List.length_map (s i).atSite).symm,?_⟩
  intro β Δ e inc j hj
  let k := fun i => (j i).cast (List.length_map (s (e i)).atSite)
  have t : Num Δ (fun i => (k i).val) := hj
  have z := h.access inc (fun i => (s (e i)).sites.rows.get (k i))
    (t.congr fun i => (Roster.rank_at _ (k i)).symm)
  have u (i : β) : (s (e i)).atSite ((s (e i)).sites.rows.get (k i)) =
      (s (e i)).pool.get (j i) := by
    simp only [Rear.pool,List.get_eq_getElem,List.getElem_map]
    rfl
  exact Eq.mp (congrArg (Local.Seen Δ) (funext u)) z
end

variable {q : α → Board}
theorem Board.Read.pull (h : Board.Read Γ q)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (k : Inclusion Γ Δ e) :
    Board.Read Δ (q ∘ e) :=
  ⟨h.prime.weaken k,h.fund.pull k,fun i => h.cap (e i),h.front.pull k,h.back.pull k⟩

end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
