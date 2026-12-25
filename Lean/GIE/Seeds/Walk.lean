module

public import GIE.Seeds.Blocks

@[expose] public section

/-! # Path lengths and pair colors on the active remainder -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

inductive Go (P : Setup n) : ℕ → Fin n → Fin n → Prop
  | zero {x : Fin n} : Go P 0 x x
  | step {k : ℕ} {x y z : Fin n} : Go P k x y → P.C.edge y z → Go P (k+1) x z

variable {P} {i j k m : ℕ}

theorem Go.one (e : P.C.edge x y) : P.Go 1 x y := .step .zero e

theorem Go.eq (a : P.Go 0 x y) : x = y := by cases a; rfl

theorem Go.append (p : P.Go i x y) (q : P.Go j y z) : P.Go (i+j) x z := by
  induction q with
  | zero => exact p
  | step _ a ih => exact (ih p).step a

theorem Go.head (e : P.C.edge x y) (p : P.Go i y z) : P.Go (i+1) x z :=
  Nat.add_comm 1 i ▸ (Go.one e).append p

theorem Go.swap (p : P.Go i x y) : P.Go i y x := by
  induction p with
  | zero => exact .zero
  | step _ a ih => exact Go.head ⟨a.2.1,a.1,a.2.2.symm⟩ ih

theorem Go.live (p : P.Go i x y) (a : P.C.rest x) : P.C.rest y := by
  cases p with
  | zero => exact a
  | step _ h => exact h.2.1

theorem Go.factor (p : P.Go k x y) (a : i+j = k) : ∃ z, P.Go i x z ∧ P.Go j z y := by
  subst k
  induction j generalizing y with
  | zero => exact ⟨_,p,.zero⟩
  | succ j ih =>
    cases p with
    | step t e =>
      obtain ⟨z,u,v⟩ := ih t
      exact ⟨z,u,v.step e⟩

theorem Go.edge (p : P.Go 1 x y) : P.C.edge x y := by
  cases p with
  | step q h => exact q.eq.symm ▸ h

theorem Go.transfer (p : P.Go i x y) (e : P.c x y = P.c u v) : P.Go i u v := by
  induction p generalizing u v with
  | zero => rw [((P.coh.same e).mp rfl)]; exact .zero
  | @step k x y z _ d ih =>
    obtain ⟨r,w⟩ := P.coh.links e
    exact (ih (w y).1).step ((P.coh.edge (w y).2).mp d)

variable (P)

theorem reachable (l : P.C.rest x) (r : P.C.rest y) : ∃ k, P.Go k x y := by
  have p := P.conn _ _ l r
  clear l r
  induction p with
  | refl => exact ⟨_,.zero⟩
  | tail _ e ih =>
    obtain ⟨k,q⟩ := ih
    exact ⟨_,q.step e⟩

def cross (x y : Fin n) := P.member x ∧ P.member y ∧ P.part x ≠ P.part y

def Minimum (k : ℕ) := ∀ ⦃x y⦄, P.cross x y → ∀ ⦃m⦄, P.Go m x y → k ≤ m

theorem shortest : ∃ k x y, P.Minimum k ∧ P.cross x y ∧ P.Go k x y := by
  let q (k : ℕ) := ∃ x y, P.cross x y ∧ P.Go k x y
  have ok : ∃ k, q k := by
    obtain ⟨D,d,a⟩ := P.other
    obtain ⟨x,v⟩ := P.exists_in d
    have z := P.identify d v
    obtain ⟨k,t⟩ := P.reachable z.1 P.live
    exact ⟨k,x,P.anchor,⟨⟨_,d,v⟩,⟨_,P.base,P.self P.live⟩,z.2 ▸ a⟩,t⟩
  obtain ⟨x,y,a,l⟩ := Nat.find_spec ok
  exact ⟨_,x,y,fun _ _ v _ p => Nat.find_min' ok ⟨_,_,v,p⟩,a,l⟩

end Setup

end GIE.Seeds
