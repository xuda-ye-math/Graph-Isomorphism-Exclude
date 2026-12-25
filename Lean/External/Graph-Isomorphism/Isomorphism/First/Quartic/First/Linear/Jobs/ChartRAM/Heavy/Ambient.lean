module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Shift

@[expose] public section

/-!
# The ambient centralizer list

The internal action is the special case of a pass that starts and
ends at the same board. Apply it to every generator. The kernel of
this action, reduced in the original domain, gives the exact list
used by the ambient chart.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Abelian.Heavy.Compute.Central GI.Faithful



section

variable (v : Atom.View) (F : BoardAt v) (g : v.G)

def internal : Board.Pass F F where
  map := (F.carry g).map
  respects w := by rw [← F.kernel_iff,← F.kernel_iff]; exact (F.carry g).respects w

theorem internal_acts : ByConj v (internal v F g) (v.act g) := by
  intro w
  change v.act (g * w.val * g⁻¹) = _
  rw [map_mul,map_mul,map_inv]

theorem ordered : F.points.map F.rank = List.finRange F.points.length := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange]
  intro i hi hj
  rw [List.getElem_map,List.getElem_finRange]
  exact Fin.ext (List.get_idxOf F.points_nodup ⟨i,by simpa using hi⟩)

end

namespace Ready

variable {α : Type} {Γ : Formula.Context α} {v : α → Atom.View}
    {F : ∀ i, BoardAt (v i)} {m : α → ℕ} (h : Ready Γ v F m)

include h

theorem marked (g : ∀ i, (v i).G) (hg : Scan.Table Γ (fun i => (v i).act (g i))) :
    Scan.Table Γ (fun i => (F i).rank.permCongr ((F i).marked (g i))) := by
  let n := fun i => (F i).points.length
  have hP : PassData Γ v F F (fun i => internal (v i) (F i) (g i))
      (fun i => (v i).act (g i)) m :=
    ⟨h,h,hg,fun i => internal_acts (v i) (F i) (g i)⟩
  apply Scan.table h.length
  apply ((hP.liftFin n).shift Sigma.snd (Num.finIndex Γ n)).congr
  intro z
  exact congrArg (fun a => ((F z.1).rank a).val)
    ((internal (v z.1) (F z.1) (g z.1)).shift_inner (g z.1) (fun _ => rfl) _)

theorem action (s : ∀ i, List (v i).G) (hs : Shown Γ v s) :
    PermList Γ (fun i => (s i).map
      ((F i).rank.permCongrHom.toMonoidHom.comp
        (RightAction.ofPerm (F i).marked).toPerm)) := by
  let n := fun i => (s i).length
  have hx := Atom.Probe.entries (l := s) (f := fun i => (v i).act) hs h.degree
  apply Atom.Probe.mapTables (l := s) _ (Atom.Probe.count (l := s)
    (f := fun i => (v i).act) hs)
  have ht := (h.liftFin n).marked (fun z => (s z.1).get z.2) hx
  apply Word.congr ht
  intro z
  dsimp only
  rw [RightAction.toPerm_ofPerm]
  rfl

theorem ambient (s : ∀ i, List (v i).G) (hs : Shown Γ v s) :
    Shown Γ v (fun i => (F i).ambient (s i)) := by
  have hx := Atom.Pointwise.kernelList v s (fun i => RightAction.ofPerm (F i).marked)
    (fun i => (F i).rank) (fun i => (F i).points) (fun i => ordered (v i) (F i))
    h.degree hs h.length (h.action s hs)
  apply Word.congr (Atom.Pointwise.reduced v _ h.degree hx)
  intro i
  dsimp only [Board.ambient]
  rw [h.domain]

end Ready
end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

