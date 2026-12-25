module

public import GIReduce.LogSquared.Tables.Width

@[expose] public section

/-!
# Building every level of a prescribed subgroup chain

The root represents the entire row group. Each subsequent level uses
one strict subgroup step. No primitive action or transitivity test is
needed in the construction of an intermediate star.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Tables

variable {T G : Type} [Group T] [Group G]

variable {B V : ℕ} (D : Listing T) (ν : G →* T)

omit [Group T] in
include D in
theorem Listing.finite : Finite T := by
  have h : Function.Surjective D.elements.get := fun x => List.get_of_mem (D.all x)
  exact Finite.of_surjective _ h

inductive Chain (B : ℕ) : Node T → Type
  | full (S : Node T) (h : S.group = ⊤) : Chain B S
  | down {S U : Node T} (h : S.group < U.group) (width : S.group.relIndex U.group ≤ B)
      (up : Chain B U) : Chain B S

def rootOfOne {n : ℕ} (ρ : RightAction G (Fin n)) (h : n = 1) : Tower B V ρ := by
  subst n
  exact .root ρ

variable (hv : Nat.card T ≤ V)

def build : {S : Node T} → Chain B S → Tower B V (S.action D ν)
  | S, .full _ h => rootOfOne _ (by rw [Node.count,h,Subgroup.index_top])
  | S, .down (U := U) h hw up =>
    letI := D.finite
    .step (S.above D U ν h.le) (S.limits D U ν h.le hw hv)
      (S.decreases D U h) (build up)

variable {m : ℕ} (τ : RightAction T (Fin m)) (i : Fin m) (ht : τ.Transitive)
    (S : Node T) (hs : S.group ≤ τ.stabilizer i)

def toRows : Layer (S.action D ν) (τ.comap ν) :=
  S.project D ν _ (τ.act i) (by
    intro x y h
    have he := (RightAction.mem_stabilizer _ _ _).mp (hs h)
    rw [τ.act_mul,τ.act_eq_iff,inv_inv] at he
    exact he.symm)
    (ht i) (fun x g => τ.act_mul i x (ν g))

theorem toRows_point (x : T) :
    (toRows D ν τ i ht S hs).parent (S.point D x) = τ.act i x := by
  simp only [toRows,Node.project,Node.descend_point]

end GI.LogSquared.Star
