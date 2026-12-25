module

public import GIE.Orbits.Select

@[expose] public section

/-! # What simultaneous agreement on all ordered pairs implies -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

open GI.RAM.First.Affine.Chart Equiv
open GIE.Tuples (Tuple rename)

variable {q : Gap} {u k : ℕ}

variable {q : Gap} {u : ℕ}

def ordered (x y : Fin u) : Tuple 2 u := ⟨[x,y],le_rfl⟩

theorem ordered_eq {x y z t : Fin u} : ordered x y = ordered z t ↔ x = z ∧ y = t := by
  rw [Subtype.ext_iff]
  simp [ordered]

namespace Detector

variable (d : Detector q)

def trial (x y : Fin d.u) : Probe q :=
  ⟨d.u,2,d.a,ordered x y,d.u*d.u⟩

def pairs (j : Fin (d.u*d.u)) := d.trial j.divNat j.modNat

def agrees := ∀ x y : Fin d.u, ∀ g, ∃ p ∈ q.P, d.a g x = d.a p x ∧ d.a g y = d.a p y

theorem short (x y : Fin d.u) : (d.trial x y).short := by
  let f (t : Fin d.u × Fin d.u) := ordered t.1 t.2
  apply Probe.small _ (Finset.univ.image f)
  · exact Finset.card_image_le.trans (by simp [trial])
  · intro g _
    exact Finset.mem_image.mpr ⟨(d.a g x,d.a g y),Finset.mem_univ _,rfl⟩

theorem matched (h : ¬ hit d.pairs) : d.agrees := by
  intro x y g
  have l : ¬(d.trial x y).success := by
    have a : d.pairs (finProdFinEquiv (x,y)) = d.trial x y := by
      change d.trial (finProdFinEquiv.symm (finProdFinEquiv (x,y))).1
        (finProdFinEquiv.symm (finProdFinEquiv (x,y))).2 = _
      rw [symm_apply_apply]
    exact fun v => h ⟨_,a.symm ▸ v⟩
  by_contra e
  refine l ((d.trial x y).complete (d.short x y) ⟨g,?_⟩)
  intro p hp v
  exact e ⟨p,hp,ordered_eq.mp (show ordered (d.a g x) (d.a g y) =
    ordered (d.a p x) (d.a p y) from v)⟩

end Detector

end GIE.Descent.Gap
