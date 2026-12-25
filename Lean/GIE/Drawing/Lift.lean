module

public import GIE.Drawing.Trace

@[expose] public section

/-! # Lifting a clique subdivision through a drawing -/

noncomputable section
namespace GIE.Drawing

open Finset GIE.Flow GIE.Density
open scoped Classical
variable {V I : Type} {G : SimpleGraph V} {X : Finset V} {E : Finset I}
variable {l r : I → V} {T : I → Finset V} {h : ℕ}

namespace Diagram

variable {e g : Pair h} {x y : V}

theorem joint (s : CliqueSubdivision (graph X E l r) h) (n : e ≠ g)
    (a : via (s.path e) x) (b : via (s.path g) x) :
    ∃ i, (s.branch i).val = x ∧ (i = e.val.1 ∨ i = e.val.2) ∧
      (i = g.val.1 ∨ i = g.val.2) := by
  obtain ⟨z,u,rfl⟩ := a
  obtain ⟨t,v,r⟩ := b
  obtain rfl := Subtype.ext r
  obtain ⟨i,rfl⟩ := s.meet _ _ n _ u v
  exact ⟨i,rfl,s.ends _ _ u,s.ends _ _ v⟩

theorem one (s : CliqueSubdivision (graph X E l r) h) (n : e ≠ g)
    (a : via (s.path e) x) (b : via (s.path g) x)
    (c : via (s.path e) y) (d : via (s.path g) y) : x = y := by
  obtain ⟨i,rfl,u,v⟩ := joint s n a b
  obtain ⟨j,rfl,w,p⟩ := joint s n c d
  by_cases z : i = j
  · rw [z]
  apply (n _).elim
  have h₁ := e.property
  have h₂ := g.property
  apply Subtype.ext
  exact Prod.ext (by omega) (by omega)

theorem lift (d : Diagram G X E l r T) (s : CliqueSubdivision (graph X E l r) h) :
    Nonempty (CliqueSubdivision G h) := by
  let b : Fin h ↪ V := s.branch.trans ⟨Subtype.val,Subtype.val_injective⟩
  choose p w using fun e => d.follow (s.path e)
  refine ⟨⟨b,fun e => (p e).toPath.val,fun e => (p e).toPath.property,?_,?_⟩⟩
  · intro e i hi
    rcases w e _ ((p e).support_toPath_subset_support hi) with ⟨z,u,v⟩|⟨j,hj,l,_⟩
    · apply s.ends
      exact (Subtype.ext v : z = s.branch i) ▸ u
    · exact (disjoint_left.mp (d.clear _ hj) l (s.branch i).property).elim
  · intro e g n z u v
    have a := w e z ((p e).support_toPath_subset_support u)
    have a' := w g z ((p g).support_toPath_subset_support v)
    rcases a with j | ⟨i,hi,m,x,y⟩ <;> rcases a' with l | ⟨k,hk,o,x',y'⟩
    · obtain ⟨i,t,_⟩ := joint s n j l
      exact ⟨i,t⟩
    · obtain ⟨vx,_,rfl⟩ := j
      exact (disjoint_left.mp (d.clear _ hk) o vx.property).elim
    · obtain ⟨vx,_,rfl⟩ := l
      exact (disjoint_left.mp (d.clear _ hi) m vx.property).elim
    · by_cases r : i = k
      · subst k
        exact (d.distinct _ hi (one s n x x' y y')).elim
      · exact (disjoint_left.mp (d.apart _ hi _ hk r) m o).elim

end Diagram

end GIE.Drawing
