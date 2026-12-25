module

public import GIE.Seeds.Maximal
public import GIE.Seeds.Leg

@[expose] public section

/-! # Every shortest endpoint color occupies fewer than h vertices per block -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

def role (x : Fin n) := univ.filter fun y => P.diag y = P.diag x

@[simp] theorem in_role : y ∈ P.role x ↔ P.diag y = P.diag x := by simp [role]

theorem like (a : P.member x) (m : y ∈ P.role x) : P.member y :=
  P.transfer a (P.in_role.mp m).symm

theorem same_count (d : D ∈ P.blocks) (e : E ∈ P.blocks) (x : Fin n) :
    (D ∩ P.role x).card = (E ∩ P.role x).card := by
  obtain ⟨i,l,rfl⟩ := P.represent.mp d
  obtain ⟨j,r,rfl⟩ := P.represent.mp e
  obtain ⟨f,a⟩ := P.common (l.trans r.symm)
  apply card_equiv f
  intro z
  rw [mem_inter,mem_inter,P.in_role,P.in_role,(a z).2.1,(a z).2.2]

theorem ample (d : D ∈ P.blocks) (a : P.member x) : (D ∩ P.role x).Nonempty := by
  rw [← card_pos,P.same_count d (P.belong a).2,card_pos]
  exact ⟨x,mem_inter.mpr ⟨P.self (P.belong a).1,P.in_role.mpr rfl⟩⟩

variable {P} {k i : ℕ}

theorem Go.stays (p : P.Go i y z) (s : P.Component (P.part x) S) (m : P.Minimum k)
    (a : P.cross x y) (u : y ∈ S) (r : i < k) : z ∈ S := by
  induction p with
  | zero => exact u
  | @step j y v w p e ih =>
    have l : w ∉ P.part x := fun h =>
      a.2.2 ((P.identify (P.belong a.1).2 h).2.symm.trans
        (m.same ⟨_,(P.belong a.1).2,h⟩ a.2.1 (p.step e).swap r))
    exact (s.next _ (ih a u (by omega)) _ e).resolve_left l

theorem cross.rim (a : P.cross x y) (m : P.Minimum k) (p : P.Go k x y)
    (s : P.Component (P.part x) S) (u : y ∈ S) : x ∈ P.rim (P.part x) S := by
  refine mem_filter.mpr ⟨P.self (P.belong a.1).1,?_⟩
  have q := p.swap
  clear p
  cases q with
  | zero => exact (a.diff rfl).elim
  | step t e => exact ⟨_,t.stays s m a u (by omega),e.2.2.symm⟩

theorem cross.small (a : P.cross x y) (m : P.Minimum k) (p : P.Go k x y)
    (d : D ∈ P.blocks) : (D ∩ P.role x).card < P.h := by
  obtain ⟨B,b,S,s,q⟩ := P.central
  rw [P.same_count d b]
  apply lt_of_le_of_lt _ (s.small b)
  apply card_le_card
  intro i h
  obtain ⟨l,u⟩ := mem_inter.mp h
  obtain ⟨e,g⟩ := P.coh.links (P.in_role.mp u).symm
  have c := a.transfer (g y).1
  have t := P.belong c.2.1
  have j := (P.identify b l).2
  have yS := q _ t.2 (fun k => c.2.2 (j.trans k.symm)) (P.self t.1)
  rw [← j] at s ⊢
  exact c.rim m (p.transfer (g y).1) s yS

end Setup

end GIE.Seeds
