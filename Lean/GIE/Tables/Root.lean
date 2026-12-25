module

public import GIE.Tables.Trace

@[expose] public section

/-! # The root cell detects colored isomorphism without any pinned vertices -/

noncomputable section
namespace GIE.Tables

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv GIE.Trees GIE.Lists

variable {u : Round} {d : ℕ}

def root (u : Round) (s : Fin 2) : Key u := finProdFinEquiv (s,⟨0,u.pos⟩)

theorem root_piece (s : Fin 2) :
    slot u 0 (root u s) = (Area.all u.n).draw (u.ink s) := by
  have e : ((root u s).divNat,(root u s).modNat) = (s,⟨0,u.pos⟩) :=
    finProdFinEquiv.symm_apply_apply _
  rw [slot,(Prod.mk.inj e).1,(Prod.mk.inj e).2]
  change (Layer.root u.n ⟨0,u.pos⟩).draw _ = _
  simp [Layer.root]

def iso (v : PairInput) :=
  ∃ p : Maps v.n, (∀ x, (v.ink 1).color (p x) = (v.ink 0).color x) ∧
    (∀ x y, (v.ink 0).graph.Adj x y ↔ (v.ink 1).graph.Adj (p x) (p y))

theorem possible {b : ℕ} (a : Candidate.Result b) :
    a ≠ none ↔ (answers a).Nonempty := by
  cases a with
  | none => exact iff_of_false (fun h => h rfl) (fun ⟨_,h⟩ => h)
  | some z =>
    refine ⟨fun _ => ⟨z.rep,?_⟩,fun _ => nofun⟩
    change z.rep * z.rep⁻¹ ∈ listGroup _
    simp

theorem root_hit (a : Solved u 0) :
    a.data (root u 1) (root u 0) ≠ none ↔ iso u.toPairInput := by
  rw [possible,a.exact,root_piece,root_piece]
  constructor
  · rintro ⟨_,p,h,_⟩
    exact ⟨p,fun x => h.color x trivial,fun x y => (h.edge x y trivial trivial).symm⟩
  · rintro ⟨p,v,e⟩
    have a : ((Area.all u.n).draw (u.ink 1)).Iso ((Area.all u.n).draw (u.ink 0)) p :=
      ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun x _ => v x,fun x y _ _ => (e x y).symm⟩
    have w : amount ((Area.all u.n).draw (u.ink 1)).mark ≤ u.b := by
      simp [Area.all,Area.draw,amount]
    exact ⟨_,p,a,restriction a.mark w⟩

end GIE.Tables
