module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Cover
public import Isomorphism.SingleExponential.Auxiliary.Operators.Column

@[expose] public section

/-!
# The aggregate vector and its corner

The incidence traversal gives individual cuts in the original
algebra. Sum their prime coordinate rows. The selected center is
obtained from the starting endpoint and the coset representative.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Covering

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, Finite (W i)]
variable [∀ i, DecidableEq (W i)]
variable {o : ∀ i, (q i).Orbit}
variable [∀ i, DecidableEq (G i)]

namespace Chart

variable (h : Chart Γ q o) (v : Presented Γ q)
    {D : ∀ i, Deck (G i)}
    (u : CoverRAM.Display Γ (fun i => (q i).u) D)
    (a : ∀ i, (o i).Index) (ha : Num Γ (fun i => (a i).val))
    (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val))

include h v

theorem shown : CoverRAM.Action Γ (fun i => (q i).u) (fun i => (o i).action) := by
  refine ⟨h.rows,?_⟩
  intro β Δ e t
  have r : Positions Δ (fun i => q (e i)) (fun i => o (e i)) :=
    ⟨(h.weaken t).rows,(h.weaken t).atRow⟩
  exact r.table (v.weaken t)

include u ha hj

theorem sum (x : ∀ i, W i) (hx : Word Γ (fun i => vector (q i).ambient.2 (x i))) :
    Word Γ (fun i => vector (q i).ambient.2
      (total (q i).P (q i).R (batch (o i) (a i) (D i) (j i)) (x i))) := by
  let n := fun i => ((D i).rows (o i).action (a i) (j i)).length
  have s := h.shown v
  have k := s.row_count u a ha j
  have l := (s.liftFin n).row (u.liftFin n) (fun z => a z.1) (ha.liftFin n)
    (fun z => j z.1) (hj.liftFin n) Sigma.snd (Num.finIndex Γ n)
  have c := h.atRow (g := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩
    (fun z => ((D z.1).rows (o z.1).action (a z.1) (j z.1)).get z.2) l
  exact v.space.target.sum k (fun i t =>
    cut (q i).P (q i).R (batch (o i) (a i) (D i) (j i) t) (x i))
      (c.cut (v.toView.liftFin n) _ (hx.liftFin n))

theorem center (d : Hand) :
    Word Γ (fun i => vector (q i).ambient.2
      (Aggregate.center d (o i) (a i) (D i) (j i)).val.val) := by
  have t := u.rep j hj
  have l := h.point a ha
  cases d
  · exact v.slide _ v.pLifts (fun i => ((o i).addr (a i)).2) l.right
      (fun i => (D i).rep (j i)) t
  · exact v.slide _ v.rLifts (fun i => ((o i).addr (a i)).1) l.left
      (fun i => (D i).rep (j i)) t

end Chart
end GI.RAM.Auxiliary.SingleExponential.Components
