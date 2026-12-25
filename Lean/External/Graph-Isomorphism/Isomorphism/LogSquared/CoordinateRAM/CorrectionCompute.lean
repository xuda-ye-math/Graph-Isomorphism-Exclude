module

public import Isomorphism.LogSquared.CoordinateRAM.CorrectionStabilizer
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Solver

@[expose] public section

/-!
# Running the scalar equation over the coefficient field
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.First.Quartic.Inflation.Affine.Correction

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Coordinates

namespace Presented

variable {α : Type} {Γ : Context α} {z : α → Task}
    {r : ∀ i, (z i).Reading}
    {b : ∀ i, (z i).Hit}
variable (h : Presented Γ z r b)
include h

theorem column (g : ∀ i, (b i).S)
    (hg : Scan.Table Γ (fun i => (z i).localAct (b i) (g i))) :
    Word Γ (fun i => ((z i).frame (b i)).rows (((z i).frame (b i)).images (g i))) := by
  let k := fun i => (z i).samples.gens.length
  let a := fun t : Σ i, Fin (k i) => (z t.1).samples.gens.get t.2
  let c := fun i => (z i).step (b i) (g i)
  have f := h.visible.field
  have ha := Elimination.all_rows (p := fun i => (z i).p) (V := fun i => (z i).F)
    (xs := fun i => (z i).samples.gens) (cs := fun i => (z i).samples.tests)
    f.width f.basis
  have prod := (f.liftFin k).mul a (fun t => c t.1) ha ((h.multiplier g hg).liftFin k)
  exact Elimination.map_rows (p := fun i => (z i).p) (V := fun i => (z i).F)
    (cs := fun i => (z i).samples.tests) (l := fun i => (z i).samples.gens)
    (fun i a => a * c i) f.height prod

theorem data : Solvable.Data Γ (fun i => (z i).frame (b i)) := by
  have f := h.visible.field
  refine ⟨f.prime,h.visible.degree,f.width,?_,f.basis,?_⟩
  · apply Word.congr h.generators
    intro i
    simp only [(z i).act_eq]
    rfl
  let l := fun i => ((z i).frame (b i)).N.gens
  have hn := Atom.Probe.count (l := l) (f := fun i => (z i).localAct (b i)) h.generators
  have ht := Atom.Probe.entries (l := l) (f := fun i => (z i).localAct (b i))
    h.generators h.visible.degree
  have hw := (h.liftFin fun i => (l i).length).column (fun t => (l t.1).get t.2) ht
  exact Affine.collect Codec.nat.list.list l (fun i g =>
    (((z i).frame (b i)).images g).map ((z i).frame (b i)).values) hn hw

theorem input : Solvable.Input Γ (fun i => (z i).job (b i)) := by
  have f := h.visible.field
  refine ⟨h.data,?_,?_⟩
  · let l := fun i => ((z i).frame (b i)).N.gens
    let k := fun i => (l i).length
    let g := fun t : Σ i, Fin (k i) => (l t.1).get t.2
    have ht := Atom.Probe.entries (l := l) (f := fun i => (z i).localAct (b i))
      h.generators h.visible.degree
    have hs := (h.liftFin k).multiplier g ht
    have he := Elimination.sub_row (Γ := Γ.bindFin k)
      (p := fun t => (z t.1).p) (V := fun t => (z t.1).F)
      (ds := fun t => (z t.1).samples.tests)
      (x := fun t => (z t.1).step (b t.1) (g t)) (y := fun _ => 1)
      (f.prime.liftFin k) hs (f.one.liftFin k)
    exact Elimination.map_rows (p := fun i => (z i).p) (V := fun i => (z i).F)
      (cs := fun i => (z i).samples.tests) (l := l)
      (fun i a => (z i).step (b i) a - 1) h.data.count he
  exact Elimination.sub_row (p := fun i => (z i).p) (V := fun i => (z i).F)
    (ds := fun i => (z i).samples.tests) (x := fun i => (z i).shift (b i))
    (y := fun _ => 1) f.prime h.target f.one

theorem result :
    Word Γ (fun i => Solvable.reply (z i).act
      (LineCorrection.exactHit (z i).ρ (z i).e (z i).Y (z i).B
        (z i).left (z i).right (b i)).answer) := by
  have hw := Solvable.solver h.input
  refine Solvable.shift (fun i => (z i).act) (fun i => (b i).S.subtype)
    (fun i => (b i).coset.rep) (fun i => ((z i).job (b i)).solve.answer)
    h.visible.degree h.rep ?_
  apply hw.congr
  intro i
  change Solvable.reply ((z i).frame (b i)).act ((z i).job (b i)).solve.answer = _
  rw [(z i).act_eq]
  rfl

end Presented
end GI.RAM.First.Quartic.Inflation.Affine.Correction
