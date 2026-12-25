module

public import Isomorphism.LogSquared.FrameRAM.TrailTables
public import Isomorphism.LogSquared.FrameRAM.TrailTests

@[expose] public section

/-! # Recovery of both frame lists and the tests for a whole frame -/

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
open GI.LogSquared.Positions GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Trail
variable {r a : α → Node} {L : ∀ i, Ledger (r i)} {j : ∀ i, Trail (r i) (a i)}
namespace Indexed
variable (u : Indexed Γ L j)
include u

theorem stamp (y : ∀ i, (a i).axes.Frame)
    (hy : Word Γ (fun i => ((j i).book (L i)).stamp (y i))) :
    Word Γ (fun i => (L i).D.stamp ((j i).larger (y i))) := by
  let b := fun i => (j i).book (L i)
  obtain ⟨r,t⟩ := Roster.halves (v := fun i => (b i).vec)
    (f := fun i => (b i).dual) (x := y) hy
  have v := Subtable.Read.translate u.vectorTable (fun i => (y i).1) r
  have w := Subtable.Read.translate u.formTable (fun i => (y i).2) t
  exact v.append w

variable {p : ∀ i, (a i).Model} (ok : ∀ i, (j i).Aligned (L i).model (p i))
include ok

theorem directory : Book.Read Γ (fun i => (j i).book (L i)) := by
  refine ⟨u.vectorTable.count,u.formTable.count,?_,?_,?_⟩
  · intro β Δ e inc y hy
    have h := Subtable.Read.rank (u.pull inc).vectorTable y hy
    have v := u.read.vector inc (fun i => (j (e i)).vec (y i)) h
    apply (u.pull inc).locate (fun i => (y i).1)
    apply v.congr
    intro i
    rw [vec_site]
  · intro β Δ e inc y hy
    have h := Subtable.Read.rank (u.pull inc).formTable y hy
    have v := u.read.form inc (fun i => (j (e i)).dual (y i)) h
    apply (u.pull inc).locate (fun i => (y i).1)
    apply v.congr
    intro i
    rw [dual_site]
  intro β Δ e inc y g hy hg
  have t := (u.pull inc).stamp y hy
  have v := (u.pull inc).lift (p := fun i => p (e i)) (fun i => ok (e i)) g hg
  apply (u.read.fixed inc (fun i => (j (e i)).larger (y i))
    (fun i => (j (e i)).chosen (L (e i)) (g i)) t v).congr
  exact fun i => congrArg bit (propext ((j (e i)).row_iff (L (e i)) (g i) (y i)))
end Indexed
end Trail

end Node

end GI.LogSquared.FrameRAM
end
