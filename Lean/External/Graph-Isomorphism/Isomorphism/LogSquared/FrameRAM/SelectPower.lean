module

public import Isomorphism.LogSquared.FrameRAM.Selection

@[expose] public section

/-! # Test extension by one generator by counting the regular orbit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.Position GI.Position.Equalizer GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM
open GI.RAM.QuarticProjection.Listed

namespace LocalSylow

variable {a : α → Input}

namespace Readable
variable (h : Readable Γ a)
include h

theorem count : Num Γ (fun i => (a i).xs.length) :=
  Atom.Probe.count (l := fun i => (a i).xs) (f := fun i => (a i).u) h.source

theorem check (l : ∀ i, List (a i).H)
    (hl : PermList Γ (fun i => (l i).map (a i).u)) :
    Num Γ (fun i => bit (Selection.Scan.power (a i).p (l i))) := by
  have elems : PermList Γ (fun i => (Selection.elements (l i)).map (a i).u) := by
    apply Seed.stages (fun i => regular (a i).H) (fun _ => 1) (fun i => (a i).u) l
      h.degree h.size hl (fun _ => Sift.orbitReps_length _ _ _)
    intro β Δ e r he g k hg hk
    have hn := h.degree.pull (Δ := Δ) e r he
    apply (bit_isZero (hg.distance_num hk hn)).congr
    intro z
    change _ = bit (1 * g z = 1 * k z)
    rw [one_mul,one_mul,Scan.distance_eq,(a _).faithful.eq_iff]
  exact Bounded.power h.prime (Atom.Probe.count (l := fun i => Selection.elements (l i))
    (f := fun i => (a i).u) elems) (fun i => (a i).prime.one_lt)

theorem step (j : ∀ i, Fin (a i).xs.length)
    (hj : Num Γ (fun i => (j i).val))
    (hl : PermList Γ (fun i => ((a i).state (j i).val).map (a i).u)) :
    PermList Γ (fun i => ((a i).state ((j i).val+1)).map (a i).u) := by
  have hx := Atom.Probe.get (l := fun i => (a i).xs) (f := fun i => (a i).u)
    h.source h.degree (i := j) hj
  have ht : PermList Γ (fun i => ((a i).trial (j i)).map (a i).u) := hl.cons hx
  apply Word.congr (Atom.Grow.test
    (p := fun i => Selection.Scan.power (a i).p ((a i).trial (j i)))
    ht hl (h.check (fun i => (a i).trial (j i)) ht))
  intro i
  simp only [Input.step (a i) (j i),apply_ite (List.map (a i).u)]

end Readable
end LocalSylow

end GI.LogSquared.FrameRAM
end
