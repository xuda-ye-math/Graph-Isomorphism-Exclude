module

public import Isomorphism.LogSquared.CoordinateRAM.PointSectionRank

@[expose] public section

/-! # Lift each generator using the first hit in the actual covering group -/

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

namespace CoverTests
variable (h : CoverTests Γ x) (g : ∀ i, (x i).A.ambient) (hg : Indexed Γ x g)
include h hg

theorem sectionTest (c d : ∀ i, (x i).Cell) (hc : Located Γ x c) (hd : Located Γ x d) :
    Num Γ (fun i => bit ((x i).raisedTurn ((x i).D.sectionAt (g i)) (c i) =
      (x i).fullPoint (d i))) := by
  let P := fun i => (x i).follows (g i) (c i).1 (d i).1
  let Q := fun i => (x i).entry (c i) *
    ((x i).D.sectionAt (g i)).val.base ((x i).axis (c i).1) = (x i).entry (d i)
  have hp : Num Γ (fun i => bit (P i)) :=
    h.outer (e := id) ⟨id,fun _ _ => rfl⟩ g hg _ _ hc.site hd.site
  let e := @Subtype.val α P
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  obtain ⟨j,hj,eq⟩ := (h.pull inc).sectionRow _ (hg.pull inc) _ _ (hc.site.weaken inc)
    (hd.site.weaken inc) (fun i => i.property)
  have he := fun i : Subtype P => (x i.val).sameColor (g i.val) i.property
  have m := h.product inc _ (fun i => ⟨(d i.val).1,j i⟩) _ (hc.pull inc)
    ⟨hd.site.weaken inc,hj⟩ (hd.pull inc) he he
  have hq : Num (Γ.reindex e) (fun i => bit (Q i.val)) := by
    apply m.congr
    intro i
    rw [eq]
  exact (guarded hp hq).congr fun i =>
    congrArg bit (propext ((x i).lifted_test ((x i).D.sectionAt (g i)) (c i) (d i)).symm)

theorem sectionTable :
    Scan.Table Γ (fun i => (x i).fullAction ((x i).D.sectionAt (g i))) := by
  apply h.toLengths.table (g := fun i => (x i).D.sectionAt (g i))
  intro β Δ e inc c d hc hd
  exact (h.pull inc).sectionTest _ (hg.pull inc) _ _ hc hd

omit hg in
theorem raised (hs : Num Γ (fun i => (x i).s.length)) :
    PermList Γ (fun i => ((x i).D.raised (x i).s).map (x i).fullAction) := by
  let n := fun i => (x i).s.length
  have t := h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have v := t.sectionTable _ (.generator Sigma.snd (Num.finIndex Γ n))
  have p := Atom.Probe.mapTables (l := fun i => (x i).s)
    (fun i => ⇑(x i).fullAction ∘ (x i).D.sectionAt) hs v
  apply Word.congr (p.append h.kernel)
  intro i
  simp only [Atlas.raised,List.map_append,List.map_map]

end CoverTests

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
