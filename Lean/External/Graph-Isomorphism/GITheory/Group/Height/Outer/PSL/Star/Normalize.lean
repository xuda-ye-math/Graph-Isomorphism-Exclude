module

public import GITheory.Group.Height.Outer.PSL.Star.Incidence
public import GITheory.Group.Height.Outer.PSL.Basis.Normal
public import GITheory.Group.Height.Outer.PSL.Normalizer.Root
public import GITheory.Group.Height.Outer.PSL.Normalizer.Graph
public import GITheory.Group.Height.Outer.PSL.Field.Star

@[expose] public section

/-!
# Normalize every coordinate root group in dimension at least three

The two stars admit the same basis over all coefficients. A reversed
orientation exchanges the two stars and is corrected by inverse transpose
on the source. The remaining roots follow by elementary commutators.
-/

namespace GI.Height.OuterBudget.Projective

open Matrix GI.Height.OuterBudget.Star
open scoped MatrixGroups

variable {n : ℕ} {F : Type*} [Field F]
    {i j : Fin (n+3)} {z : PSL(n+3,F)} {r : Ray F (Fin (n+3) → F)}

theorem read_basis (B : Module.Basis (Fin (n+3)) F (Fin (n+3) → F))
    (hij : i ≠ j) (c : F) (hr : r.Rep z)
    (h : ∀ t, r.f t • r.v = (c * B.repr t j) • B i) :
    glConj (basisConj B) z = root hij c := by
  obtain ⟨g,rfl,hg⟩ := hr
  exact basisConj_root B g hij c (fun t => (hg t).trans (congrArg (t + ·) (h t)))

theorem normalize [Finite F] (e : MulAut PSL(n+3,F)) :
    ∃ g : GL (Fin (n+3)) F, Preserves (glConj g * e) ∨ Preserves (glConj g * e * graph) := by
  choose X hX using fun i : Fin (n+2) × Fˣ =>
    Star.image e (Fin.succ_ne_zero i.1) i.2
  choose Y hY using fun i : Fin (n+2) × Fˣ =>
    Star.image e (Fin.succ_ne_zero i.1).symm i.2
  rcases (configuration e X Y hX hY).normal with ⟨B,hB⟩|⟨B,hB⟩
  · refine ⟨basisConj B, Or.inl (preserves_of_star _ ?_)⟩
    intro i a
    obtain ⟨c,d,_,_,hx,hy⟩ := hB i a
    exact ⟨c,d,read_basis B (Fin.succ_ne_zero i) c (hX (i,a)) hx,
      read_basis B (Fin.succ_ne_zero i).symm d (hY (i,a)) hy⟩
  refine ⟨basisConj B, Or.inr (preserves_of_star _ ?_)⟩
  intro i a
  obtain ⟨c,d,_,_,hy,hx⟩ := hB i (-a)
  refine ⟨c,d,?_,?_⟩
  · change glConj (basisConj B) (e (graph (root _ _))) = _
    rw [graph_root]
    exact read_basis B (Fin.succ_ne_zero i) c (hY (i,-a)) hy
  change glConj (basisConj B) (e (graph (root _ _))) = _
  rw [graph_root]
  exact read_basis B (Fin.succ_ne_zero i).symm d (hX (i,-a)) hx

end GI.Height.OuterBudget.Projective
