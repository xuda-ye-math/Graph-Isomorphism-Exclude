module

public import GIReduce.Auxiliary.SingleExponential.Operators.Kernel
public import GIReduce.Auxiliary.SingleExponential.Operators.Labels
public import GIReduce.Auxiliary.SingleExponential.Operators.Domain
public import GIReduce.Auxiliary.SingleExponential.Forest.ShortList

@[expose] public section

/-!
# An ordered exhaustive list of small-space trials

There is no need to distinguish the cases of the existence proof or
to construct generators of a label stabilizer. Try every short pair
and let the orbit rank test discard any unsuccessful rows.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Escape

open Module GI.FiniteAlgebra Equiv Submodule Forest.ShortList
open scoped commutatorElement

variable {X G : Type} [Fintype X] [DecidableEq X] [Group G]
    (d : Tables.Subset.Domain X) (π : G →* Perm X) (hinj : Function.Injective π)

def points := (List.finRange (PaintOrder.slots d).length).map (PaintOrder.number d).symm

theorem all_points (x : Coloring.Domain X) : x ∈ points d :=
  List.mem_map.mpr ⟨_,List.mem_finRange _,(PaintOrder.number d).symm_apply_apply x⟩

variable {p n : ℕ} [Fact p.Prime] {F A : Type} [Field F] [Ring A]
    [Algebra (ZMod p) F] [Algebra (ZMod p) A] [Algebra F A] [IsScalarTower (ZMod p) F A]
    (b : Basis (Fin n) (ZMod p) A) (ρ : G →* A ≃ₐ[F] A) (e : Label A)

def pairRows (r t : G) :=
  twistedRows b e ((ρ ⁅r,t⁆).toLinearMap.restrictScalars (ZMod p))

def pairs := (short π hinj d).flatMap fun r =>
  (short π hinj d).flatMap fun t => pairRows b ρ e r t

variable [Fintype (Label A)]

def indicators := ((points d) ×ˢ (points d)).map fun z => column ρ π e z.1 z.2

variable [Finite A] [IsSemisimpleRing A]

def trials := (LabelOrder.values b).flatMap fun i =>
  indicators d π ρ i ++ cornerRows b i ++ pairs d π hinj b ρ i

theorem complete (V : Submodule F A) (hV : Candidate π ρ V) :
    V ≤ span F {z | z ∈ trials d π hinj b ρ ∧ z ∈ V} := by
  have rows (l : List A) (U : Submodule F A) (hl : ∀ z ∈ l, z ∈ trials d π hinj b ρ)
      (he : rowSpan (ZMod p) l = U.restrictScalars (ZMod p)) :
      U ≤ span F {z | z ∈ trials d π hinj b ρ ∧ z ∈ U} := by
    intro x hx
    have h : x ∈ rowSpan (ZMod p) l := he.ge hx
    refine span_mono (R := F) ?_ (span_le_restrictScalars (ZMod p) F {z | z ∈ l} h)
    exact fun z hz => ⟨hl z hz,he.le (row_mem hz)⟩
  cases hV with
  | indicator i u v =>
    rw [span_singleton_le_iff_mem]
    refine subset_span ⟨List.mem_flatMap.mpr ⟨i,(Residue.Center.prime b).full i,?_⟩,
      mem_span_singleton_self _⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨(u,v),List.mem_product.mpr ⟨all_points d u,all_points d v⟩,rfl⟩))
  | corner i =>
    apply rows _ _ _ (corner_span_restrict b i)
    exact fun z hz => List.mem_flatMap.mpr ⟨i,(Residue.Center.prime b).full i,
      List.mem_append_left _ (List.mem_append_right _ hz)⟩
  | twisted i r t hr ht =>
    apply rows _ _ _ (twisted_span b i ρ ⁅r,t⁆)
    exact fun z hz => List.mem_flatMap.mpr ⟨i,(Residue.Center.prime b).full i,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,(mem_short π hinj d r).mpr hr,
        List.mem_flatMap.mpr ⟨t,(mem_short π hinj d t).mpr ht,hz⟩⟩)⟩

variable (J : Subalgebra F A) (hp : J ≠ ⊤)

open scoped Classical

def passed := (trials d π hinj b ρ).filter fun z => decide (Good ρ J (Fintype.card X) z)

include hp in
theorem nonempty : passed d π hinj b ρ J ≠ [] := by
  obtain ⟨z,hz,h⟩ := witness π ρ J hinj hp _ (complete d π hinj b ρ)
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hz,decide_eq_true h⟩ :
    z ∈ passed d π hinj b ρ J)

def selected := (passed d π hinj b ρ J).head (nonempty d π hinj b ρ J hp)

theorem selected_good : Good ρ J (Fintype.card X) (selected d π hinj b ρ J hp) :=
  of_decide_eq_true (List.mem_filter.mp (List.head_mem (nonempty d π hinj b ρ J hp))).2

end GI.Auxiliary.SingleExponential.Operators.Escape
