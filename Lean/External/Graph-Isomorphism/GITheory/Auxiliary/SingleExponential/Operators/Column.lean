module

public import GITheory.Auxiliary.SingleExponential.Operators.Orbit
public import GITheory.Auxiliary.SingleExponential.Operators.Row
public import GITheory.Vector.Selection.Large

@[expose] public section

/-!
# Detecting a missing central idempotent with a short orbit

A row entry gives an indicator on the set of primitive central labels.
The product of the indicators lit at the missing label isolates it.
Hence at least one of these indicators already lies outside the second
algebra. Only its column changes under the group.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Escape

open Equiv GI.FiniteAlgebra Coloring Components Module
open scoped Classical

variable {F G A : Type} [Field F] [Group G] [Ring A] [Algebra F A]
    (ρ : G →* A ≃ₐ[F] A) (J : Subalgebra F A)

def labels : G →* Perm (Label A) where
  toFun g := labelPerm (ρ g).toRingEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def stabilizer (e : Label A) := (RightAction.ofPerm (labels ρ)).stabilizer e

theorem fixes (e : Label A) (g : stabilizer ρ e) : ρ g.val e.val = e.val := by
  have h : (labels ρ g.val).symm e = e := g.property
  exact congrArg Subtype.val ((labels ρ g.val).symm_apply_eq.mp h).symm

variable [Fintype (Label A)]

theorem label_count (h : ∀ e : Label A, e.val ∈ J) [Finite A] :
    Nat.card (Label A) ≤ finrank F J := by
  let v : Label A → J := fun e => ⟨e.val,h e⟩
  have hv : LinearIndependent F v := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf e
    have H : (∑ i, f i • i.val) * e.val = (0 : A) := by
      simpa [v] using congrArg (fun x : J => x.val * e.val) hf
    rw [Finset.sum_mul, Finset.sum_eq_single e] at H
    · rw [smul_mul_assoc, e.property.1.eq] at H
      exact (smul_eq_zero.mp H).resolve_right e.property.2.2.1
    · intro i _ hi
      rw [smul_mul_assoc, label_mul_eq_zero hi, smul_zero]
    simp
  rw [Nat.card_eq_fintype_card]
  exact hv.fintype_card_le_finrank

theorem stabilizer_index (h : ∀ e : Label A, e.val ∈ J) [Finite A] (e : Label A) :
    (stabilizer ρ e).index ≤ finrank F J :=
  (Selection.index_stabilizer _ _).trans (label_count J h)

variable {X : Type} [Fintype X] [DecidableEq X] (π : G →* Perm X)
    (e : Label A)

def lit (u v : Domain X) (i : Label A) :=
  Representation.Label.rowFrom (labels ρ) π e i u v

def column (u v : Domain X) : A := ∑ i : Label A, if lit ρ π e u v i then i.val else 0

theorem column_mul (u v : Domain X) (i : Label A) :
    column ρ π e u v * i.val = if lit ρ π e u v i then i.val else 0 := by
  rw [column,Finset.sum_mul,Finset.sum_eq_single i]
  · split <;> simp [i.property.1.eq]
  · intro j _ h
    split <;> simp [label_mul_eq_zero h]
  simp

theorem column_act (u v : Domain X) (g : G) :
    ρ g (column ρ π e u v) = column ρ π e u (move X (π g) v) := by
  rw [column,column,map_sum]
  conv_rhs => rw [← Equiv.sum_comp (labels ρ g)]
  apply Finset.sum_congr rfl
  intro i _
  have h : lit ρ π e u (move X (π g) v) (labels ρ g i) ↔ lit ρ π e u v i :=
    Representation.Label.rowFrom_act _ _ _ _ _ _ _
  rw [if_congr h rfl rfl, apply_ite (ρ g), map_zero]
  rfl

theorem column_rank [Finite A] (u v : Domain X) :
    finrank F (orbit ρ (column ρ π e u v)) ≤ 2 ^ (8003 * Fintype.card X) := by
  refine (rank_range ρ _ (column ρ π e u) ?_).trans (domain_card _)
  intro g
  rw [column_act]
  exact Submodule.subset_span (Set.mem_range_self _)

omit [Fintype (Label A)] in
theorem separates (hπ : Function.Injective π) (i : Label A)
    (h : ∀ u v, lit ρ π e u v e → lit ρ π e u v i) : e = i :=
  Representation.Label.distinguishFrom (labels ρ) π hπ ⟨1,by simp⟩ h

theorem missing [Finite A] (hπ : Function.Injective π) (he : e.val ∉ J) :
    ∃ u v, column ρ π e u v ∉ J := by
  by_contra! hall
  let I := Domain X × Domain X
  let _ := Fintype.ofFinite I
  let on := fun (p : I) => lit ρ π e p.1 p.2
  let P := fun (s : Finset I) i => ∀ p ∈ s, on p i
  have prod (s : Finset I) : ∃ a ∈ J, ∀ i : Label A, a * i.val = if P s i then i.val else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,J.one_mem,by simp [P]⟩
    | @insert p s _ ih =>
      obtain ⟨a,ha,eq⟩ := ih
      refine ⟨a * column ρ π e p.1 p.2,J.mul_mem ha (hall _ _),fun i => ?_⟩
      have h : P (insert p s) i ↔ on p i ∧ P s i := by simp [P]
      rw [mul_assoc, column_mul]
      by_cases hp : on p i
      · rw [ite_eq_left hp,eq,if_congr (h.trans (and_iff_right hp)) rfl rfl]
      rw [ite_eq_right hp,mul_zero,ite_eq_right (fun h' => hp (h.mp h').1)]
  obtain ⟨a,ha,eq⟩ := prod (Finset.univ.filter fun p => on p e)
  suffices a = e.val from he (this ▸ ha)
  apply (cornerEquiv F).injective
  funext i
  rw [cornerEquiv_apply,cornerEquiv_apply]
  apply Subtype.ext
  rw [project_apply,project_apply,eq]
  split
  · rename_i h
    obtain rfl := separates ρ π e hπ i fun u v hp =>
      h (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
    exact e.property.1.eq.symm
  rename_i h
  exact (label_mul_eq_zero (show e ≠ i by
    rintro rfl
    exact h fun _ hp => (Finset.mem_filter.mp hp).2)).symm

end GI.Auxiliary.SingleExponential.Operators.Escape
