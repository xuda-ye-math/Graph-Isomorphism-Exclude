module

public import Isomorphism.LogSquared.FrameRAM.LocalPull

@[expose] public section

/-! # Recover local tables from the mask and the retained action -/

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
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service
variable {r W u : α → ℕ} {v : α → Node} {l : ∀ i, List (v i).v.P.I}
  {m : ∀ i, (v i).Model} {t : ∀ i, Inventory (v i).profile (r i) (W i) (u i)}

namespace Loaded
variable {a : α → Node} {p : ∀ i, (a i).Model} {j : ∀ i, Trail (v i) (a i)}
  {L : ∀ i, Trail.Ledger (v i)}

theorem restore (d : Loaded Γ (v := v) (fun i => (L i).order) (fun i => (L i).model) t)
    (b : Trail.Indexed Γ L j) (ok : ∀ i, (j i).Aligned (L i).model (p i))
    {s : ∀ i, Inventory (a i).profile (r i) (W i) (u i)} (k : ∀ i, Keeps (j i) (t i) (s i)) :
    Loaded Γ (v := a) (fun i => (j i).rows (L i)) p s := by
  refine ⟨?_,?_,?_,?_⟩
  · intro β Δ e inc y hy
    have h := d.front inc (fun i => (j (e i)).old (L (e i)) (y i)) ((b.pull inc).previous y hy)
    refine Eq.mp (congrArg (Seen Δ) (funext ?_)) h
    intro i
    rw [Trail.index]
    exact (k (e i)).front _
  · intro β Δ e inc y hy g hg
    apply (d.label inc (fun i => (j (e i)).old (L (e i)) (y i)) ((b.pull inc).previous y hy)
      (fun i => (j (e i)).pad (g i)) (pad (e := e) ok g hg)).congr
    intro i
    rw [Trail.index]
    exact (k (e i)).label _ _
  · exact Eq.mp (congrArg (ListRead Γ) (funext fun i => (k i).pool)) d.pool
  · intro β Δ e inc g hx hg
    have h := fun i => (k (e i)).back (g i) (hx i)
    apply Word.congr (d.back inc (fun i => (j (e i)).pad (g i))
      (fun i => (h i).choose) (pad (e := e) ok g hg))
    exact fun i => congrArg Codec.nat.list.put (h i).choose_spec

end Loaded
end Local

end Node

end GI.LogSquared.FrameRAM
end
