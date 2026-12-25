module

public import GIReduce.Bound.Height.Preimage

@[expose] public section

/-!
# One generator-list update of the height residual

The maps come from the simple section scan. The algorithm filters
them by the earlier lists, computes the relative commutator group,
then intersects the surviving kernels on permutation domains.
-/

namespace GI.Height.Compute

open Service Function Subgroup Vector.Affine.Search

variable {G H X : Type} [Group G] [Group H] [Fintype X] [DecidableEq X] [DecidableEq G]

abbrev Pricer := ∀ {T Y : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
  [Fintype Y] [DecidableEq Y] [DecidableEq T], Domain T Y →
  (s : List T) → listGroup s = ⊤ → Fee T

namespace Projection

variable {n : ℕ} (y : Projection G n) (a : Pricer) (s : List G) (hs : listGroup s = ⊤)

def rate : Fee y.T :=
  a y.domain (s.map y.p) (by rw [listGroup_map,hs,Subgroup.map_top_of_surjective _ y.onto])

end Projection

variable {n : ℕ} (D : Domain G X)

def intersect (s : List G) : List (Projection G n) → List G
  | [] => D.reduce s
  | y::l => intersect (y.restrict D s) l

theorem intersect_short (s : List G) (l : List (Projection G n)) :
    (intersect D s l).length ≤ Fintype.card X ^ 2 := by
  induction l generalizing s with
  | nil => exact D.reduce_bound _
  | cons _ _ ih => exact ih _

theorem intersect_iff (s : List G) (l : List (Projection G n)) (g : G) :
    g ∈ listGroup (intersect D s l) ↔ g ∈ listGroup s ∧ ∀ y ∈ l, y.p g = 1 := by
  induction l generalizing s with
  | nil => simp [intersect,D.reduce_eq]
  | cons y l ih =>
    rw [intersect,ih,y.restrict_eq,Subgroup.mem_inf,MonoidHom.mem_ker,
      List.forall_mem_cons,and_assoc]

variable {F : Subgroup G} [F.Normal] (a : Pricer) (E : Domain F X)
    (s : List F) (hs : listGroup s = ⊤) (B : Node F (Fintype.card X))
    (r : ℕ → List G) (j : ℕ)

def active := (simpleMaps E s hs B).filter fun y => y.paid (y.rate a s hs) E s r j

def initial := NormalList.derived E.ρ E.points s 1 ++ B.gens

def step := intersect E (initial E s B) (active a E s hs B r j)

theorem step_short : (step a E s hs B r j).length ≤ Fintype.card X ^ 2 := intersect_short _ _ _

theorem active_length : (active a E s hs B r j).length ≤ Fintype.card X ^ 2 :=
  (List.length_filter_le _ _).trans (simpleMaps_length E s hs B)

variable [Finite G] [Finite H] (π : G →* H) (hπ : Surjective π)
    (hB : B.group = (π.subgroupMap F).ker) (hK : π.ker ≤ F)
    (hr : ∀ i ≤ j, listGroup (r i) = (residual i H).comap π)

include hπ hB hK hr in
theorem active_iff (z : F) : (∀ y ∈ active a E s hs B r j, y.p z = 1) ↔
    Eligible π (j+1) F z := by
  constructor
  · intro h T _ _ _ _ p hp hk ha
    obtain ⟨y,hy,e,he⟩ := simpleMaps_complete E s hs B p hp (hB.le.trans hk)
    have ha' : Paid (j+1) y.p := ha.equiv e.symm (fun x => by rw [← he,e.symm_apply_apply])
    have hm : y ∈ active a E s hs B r j := List.mem_filter.mpr
      ⟨hy,(y.paid_preimage π hπ _ E s hs hK r j hr).mpr ha'⟩
    rw [← he,h y hm,map_one]
  intro h y hy
  obtain ⟨hm,ht⟩ := List.mem_filter.mp hy
  exact h y.T y.p y.onto (hB.ge.trans (simpleMaps_sound E s hs B hm))
    ((y.paid_preimage π hπ _ E s hs hK r j hr).mp ht)

include hπ hB hr in
theorem step_iff (hF : F = (residual j H).comap π) (z : F) :
    z ∈ listGroup (step a E s hs B r j) ↔ z.val ∈ (residual (j+1) H).comap π := by
  have hk : π.ker ≤ F := hF.ge.trans' (π.ker_le_comap _)
  rw [step,intersect_iff,active_iff a E s hs B r j π hπ hB hk hr,initial,listGroup_append,
    NormalList.derived_correct _ _ _ E.faithful E.covers hs,Subgroup.derivedSeries_one,B.generated,hB,
    preimage_succ π hπ hF]

end GI.Height.Compute
