module

public import Isomorphism.LogSquared.FrameRAM.TrailRank

@[expose] public section

/-! # Translate a local deletion mask to a root mask -/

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

theorem hit (C : Finset a.v.P.I) (x : Fin L.order.length) :
    L.order.get x ∈ C.image j.site ↔
      ∃ k : Fin (j.rows L).length, (j.rows L).get k ∈ C ∧ (j.old L k).val = x.val := by
  constructor
  · intro e
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp e
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp ((j.slots L).all y)
    refine ⟨k,?_,?_⟩
    · rw [hk]; exact hy
    exact congrArg Fin.val (L.nd.get_inj_iff.mp
      ((j.index L k).trans ((congrArg j.site hk).trans he)))
  rintro ⟨k,hk,he⟩
  exact Finset.mem_image.mpr ⟨_,hk,(j.index L k).symm.trans (congrArg L.order.get (Fin.ext he))⟩

variable {r a : α → Node} {L : ∀ i, Ledger (r i)} {j : ∀ i, Trail (r i) (a i)}
namespace Indexed
variable (u : Indexed Γ L j)
include u

theorem expand (C : ∀ i, Finset (a i).v.P.I)
    (h : Mask Γ a (fun i => (j i).rows (L i)) C) :
    Mask Γ r (fun i => (L i).order) (fun i => (C i).image (j i).site) := by
  intro β Δ e inc x hx
  let k := fun i => ((j (e i)).rows (L (e i))).length
  have ie : Inclusion Γ (Δ.bindFin k) (e ∘ Sigma.fst) :=
    ⟨some ∘ inc.port,fun s z => inc.value s z.1⟩
  have hk := Num.finIndex Δ k
  have test := bit_and (h ie Sigma.snd hk)
    (bit_eq_num ((u.pull ie).previous Sigma.snd hk) (hx.liftFin k))
  apply (bit_exists (q := fun i t =>
    ((j (e i)).rows (L (e i))).get t ∈ C (e i) ∧
    ((j (e i)).old (L (e i)) t).val = (x i).val)
    (u.table.count.weaken inc) test).congr
  intro i
  exact congrArg bit (propext ((j (e i)).hit (L (e i)) (C (e i)) (x i)).symm)
end Indexed
end Trail

end Node

end GI.LogSquared.FrameRAM
end
