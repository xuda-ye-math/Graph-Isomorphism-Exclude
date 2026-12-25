module

public import GIReduce.LogSquared.Tables.Refinement

@[expose] public section

/-!
# Projecting or appending a chain

The homomorphism can have a kernel. Start at its range, discard any
repeated images and keep the same bound on every adjacent index.
The membership predicate for an image scans the given source list.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Tables

variable {T G : Type} [Group T] [Group G]
variable [DecidableEq T] (D : Listing T) (A : Listing G) (φ : G →* T)

def Node.image (S : Node G) : Node T where
  group := S.group.map φ
  test y := by
    let := S.test
    refine decidable_of_iff (∃ x ∈ A.elements, x ∈ S.group ∧ φ x = y) ?_
    exact ⟨fun ⟨x,_,hx,e⟩ => ⟨x,hx,e⟩,fun ⟨x,hx,e⟩ => ⟨x,A.all _,hx,e⟩⟩

omit [DecidableEq T] in
theorem image_step [Finite G] (S U : Subgroup G) :
    (S.map φ).relIndex (U.map φ) ≤ S.relIndex U := by
  rw [← Subgroup.relIndex_comap]
  exact Nat.le_of_dvd (show 0 < (S.subgroupOf U).index from Subgroup.index_pos)
    (Subgroup.relIndex_dvd_of_le_left U (Subgroup.le_comap_map φ S))

variable {B : ℕ} {X : Node T}

def append (start : Chain B X) (hx : X.group = φ.range) :
    {S : Node G} → Chain B S → Chain B (S.image A φ)
  | S, .full _ he =>
    have h : X = S.image A φ := Node.equal (by
      change X.group = S.group.map φ
      rw [hx,he,Subgroup.map_top])
    h ▸ start
  | S, .down (U := U) h hw up =>
    have := A.finite
    extend D (S := S.image A φ) (U := U.image A φ) (Subgroup.map_mono h.le)
      ((image_step φ S.group U.group).trans hw) (append start hx up)

def top (T : Type) [Group T] : Node T := ⟨⊤,fun _ => isTrue (Subgroup.mem_top _)⟩

def projectChain (ho : Function.Surjective φ) {S : Node G} (C : Chain B S) :
    Chain B (S.image A φ) :=
  append D A φ (.full (top T) rfl) (φ.range_eq_top_of_surjective ho).symm C

variable {m E : ℕ} (τ : RightAction T (Fin m)) (i : Fin m)

def projectRefinement (ho : Function.Surjective φ) (C : Refinement (τ.comap φ) i B E) :
    Refinement τ i B E where
  last := C.last.image A φ
  chain := projectChain D A φ ho C.chain
  stops := Subgroup.map_le_iff_le_comap.mpr C.stops
  leaves := by
    have := A.finite
    exact (Nat.le_of_dvd Subgroup.index_pos (C.last.group.index_map_dvd ho)).trans C.leaves

end GI.LogSquared.Star
