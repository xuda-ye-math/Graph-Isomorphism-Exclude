module

public import GIE.Routes.Family

@[expose] public section

/-! # No minimum-charge arm passes through an unused bag -/

noncomputable section
namespace GIE.Routes

open Finset GIE.Flow GIE.Packing GIE.Density
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B D U : Finset V} {x y z : V}
variable {M : Finset (Finset V)}
variable {I : Type} {a : I ↪ V} {f : I → Line G} {i j r : I} {p q : Line G}
variable [Fintype I]

def unused (f : I → Line G) (A : Finset V) := ∀ i, (f i).dest ≠ A

def clean (f : I → Line G) (i : I) := ∀ j, (f j).visit (f i).dest → j = i

namespace Optimal

variable (s : Optimal U M a f) (w : Bags G U M)

theorem retain (s : Optimal U M a f) {g : I → Line G} (v : Family U M a g)
    (l : price M g ≤ price M f) : Optimal U M a g :=
  ⟨v,fun h t => l.trans (s.least h t)⟩

theorem avoid (s : Optimal U M a f) (w : Bags G U M) (d : D ∈ M)
    (u : unused f D) (i : I) : ¬ (f i).visit D := by
  rintro ⟨y,l,b⟩
  obtain ⟨p,v,e,_,c⟩ := (s.path i).truncate w d l b
  have k := s.single v (fun j t => ⟨by rw [e]; exact (u _).symm,
    fun x h => (s.sep t.symm).2 x (c.sub h)⟩)
  have a := s.least _ k
  have h := c.strict ((u i).trans_eq e.symm)
  have g := update_cost i p M f
  omega

theorem exchange (s : Optimal U M a f) (w : Bags G U M) (e : i ≠ j)
    (t : (f i).visit (f j).dest) : ¬ (f j).visit (f i).dest := by
  obtain ⟨x,hx,b⟩ := t
  rintro ⟨y,hy,c⟩
  obtain ⟨p,u,r,_,h⟩ := (s.path i).truncate w (s.path j).bag hx b
  obtain ⟨q,v,l,_,g⟩ := (s.path j).truncate w (s.path i).bag hy c
  have z := s.two e u v
    ⟨by rw [r,l]; exact (s.sep e.symm).1,fun z a b => (s.sep e).2 z (h.sub a) (g.sub b)⟩
    (fun k d a =>
      ⟨⟨by rw [r]; exact (s.sep a.symm).1,fun z t => (s.sep d.symm).2 z (h.sub t)⟩,
       ⟨by rw [l]; exact (s.sep d.symm).1,fun z t => (s.sep a.symm).2 z (g.sub t)⟩⟩)
  have l₁ := h.strict (by rw [r]; exact (s.sep e).1)
  have l₂ := g.strict (by rw [l]; exact (s.sep e.symm).1)
  have m := s.least _ z
  have a₁ := update_cost i p M f
  have a₂ := update_cost j q M (Function.update f i p)
  rw [Function.update_of_ne e.symm] at a₂
  omega

end Optimal

end GIE.Routes
