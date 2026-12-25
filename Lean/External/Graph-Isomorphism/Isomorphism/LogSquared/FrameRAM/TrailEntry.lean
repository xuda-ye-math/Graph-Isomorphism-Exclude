module

public import Isomorphism.LogSquared.FrameRAM.TrailRank
public import Isomorphism.LogSquared.FrameRAM.TrailTests

@[expose] public section

/-! # Root access to passive points, local labels and weights -/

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
variable {r a : Node} (j : Trail r a) (L : Ledger r)
abbrev pointsList := L.ys.map j.points.symm
abbrev atPoint (x : Fin (j.pointsList L).length) : Fin L.ys.length :=
  ⟨x.val,by simpa [pointsList] using x.isLt⟩

theorem at_eq (x : Fin (j.pointsList L).length) :
    L.ys.get (j.atPoint L x) = j.points ((j.pointsList L).get x) := by
  simp [pointsList,atPoint]

variable {r a : α → Node} {L : ∀ i, Ledger (r i)} {j : ∀ i, Trail (r i) (a i)}
namespace Indexed
variable (u : Indexed Γ L j)
include u

variable {p : ∀ i, (a i).Model} (ok : ∀ i, (j i).Aligned (L i).model (p i))
include ok

theorem passive : PointsRead Γ a (fun i => (j i).pointsList (L i)) := by
  refine ⟨?_,u.points.count.congr (fun _ => by simp [pointsList]),?_⟩
  · exact fun i y => List.mem_map.mpr ⟨_,u.points.full i ((j i).points y),
      (j i).points.symm_apply_apply y⟩
  intro β Δ e inc x hx g hg
  have w := (u.pull inc).lift (p := fun i => p (e i)) (fun i => ok (e i)) g hg
  apply (u.points.tests inc (fun i => (j (e i)).atPoint (L (e i)) (x i)) hx
    (fun i => (j (e i)).chosen (L (e i)) (g i)) w).congr
  intro i
  dsimp only
  rw [at_eq]
  exact congrArg bit (propext ((j (e i)).fixes_iff (L (e i)) (g i) _))

theorem weights : Weights Γ a (fun i => (j i).rows (L i)) := by
  refine ⟨⟨fun i => ((j i).slots (L i)).all,u.table.count,?_⟩,
    fun i => ((j i).slots (L i)).unique,?_⟩
  · intro β Δ e inc g x hg hx
    have w := (u.pull inc).lift (p := fun i => p (e i)) (fun i => ok (e i)) g hg
    apply (u.entry.idle inc (fun i => (j (e i)).chosen (L (e i)) (g i))
      (fun i => (j (e i)).old (L (e i)) (x i)) w ((u.pull inc).previous x hx)).congr
    intro i
    rw [index]
    exact congrArg bit (propext ((j (e i)).quiet_iff (L (e i)) (g i) _))
  let k := fun i => ((j i).rows (L i)).length
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have w := (u.pull inc).previous Sigma.snd (Num.finIndex Γ k)
  have hw : Num (Γ.bindFin k) (fun z => (r z.1).v.P.u
      ((L z.1).order.get ((j z.1).old (L z.1) z.2))) := by
    apply (w.add (Num.const _ 1)).ones.letWord
    let f := fun z : Σ i, Fin (k i) => (⟨z.1,(j z.1).old (L z.1) z.2⟩ :
      Σ i, Fin (L i).order.length)
    exact u.entry.weight.ones.pull f (Option.map some) (by rintro (_|_) _ <;> rfl)
  apply hw.congr
  intro z
  rw [index]
  exact ((j z.1).weight _).symm
end Indexed
end Trail

end Node

end GI.LogSquared.FrameRAM
end
