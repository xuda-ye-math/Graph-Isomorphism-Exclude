module

public import GIReduce.Bound.Height.AlignedTables.Labels

@[expose] public section

/-!
# Computing the classes of equal residual stabilizers

A point of a fixed row gets the least name in that row with the
same stabilizer. Each inclusion test uses one Schreier list and
tests its generators at the other point.
-/

namespace GI.Faithful.Linked

namespace Names

variable {G : Type} [Group G] {n : ℕ} (ρ : G →* Perm n) (s : List G) (p q : Fin n)

def fixes := (Sift.stabilizerList (RightAction.ofPerm ρ) p s).all (fun g => decide (ρ g q = q))

theorem fixes_iff : fixes ρ s p q = true ↔ ∀ g ∈ listGroup s, ρ g p = p → ρ g q = q := by
  let τ := RightAction.ofPerm ρ
  have hh (x : Fin n) (g : G) : g ∈ τ.stabilizer x ↔ ρ g x = x :=
    ((ρ g).symm_apply_eq).trans eq_comm
  rw [fixes,List.all_eq_true]
  simp only [decide_eq_true_eq,← hh]
  change (∀ g ∈ Sift.stabilizerList τ p s, g ∈ τ.stabilizer q) ↔ _
  rw [show (∀ g ∈ Sift.stabilizerList τ p s, g ∈ τ.stabilizer q) ↔
      listGroup (Sift.stabilizerList τ p s) ≤ τ.stabilizer q by
    symm
    exact Subgroup.closure_le _, Sift.stabilizerList_correct]
  exact ⟨fun h g hg hp => h ⟨hg,hp⟩,fun h g hg => h g hg.1 hg.2⟩

def both := fixes ρ s p q && fixes ρ s q p

theorem both_iff : both ρ s p q = true ↔
    ∀ g ∈ listGroup s, ρ g p = p ↔ ρ g q = q := by
  rw [both,Bool.and_eq_true,fixes_iff,fixes_iff]
  exact ⟨fun h g hg => ⟨h.1 g hg,h.2 g hg⟩,
    fun h => ⟨fun g hg => (h g hg).mp,fun g hg => (h g hg).mpr⟩⟩

end Names

namespace Presented.Cuts

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] [DecidableEq G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (T : x.Cuts)

noncomputable def generators (i : Fin k) :=
  if T.select i then x.residualList (T.level i) else []

theorem generated_row (i : Fin k) :
    (listGroup (T.generators i)).map (x.P.original.coordinate i) = T.removed i := by
  unfold generators removed
  split
  · rw [x.residualList_eq]
    exact residual.map _ (QuotientGroup.mk'_surjective _) _
  simp [listGroup]
  exact Subgroup.map_bot _

theorem short (i : Fin k) : (T.generators i).length ≤ m^2 := by
  unfold generators
  split
  · exact x.residual_short _
  exact Nat.zero_le _

noncomputable def same (p q : Fin n) :=
  let i := x.P.owner p
  decide (x.P.owner q = i) && Names.both (x.P.cut i) (T.generators i) p q

theorem same_iff (p q : Fin n) : T.same p q = true ↔ x.P.owner q = x.P.owner p ∧
    ∀ w ∈ T.removed (x.P.owner p), x.realize _ w p = p ↔ x.realize _ w q = q := by
  simp only [same,Bool.and_eq_true,decide_eq_true_eq,Names.both_iff]
  apply and_congr_right'
  rw [← T.generated_row]
  constructor
  · rintro h _ ⟨g,hg,rfl⟩
    exact h _ hg
  intro h g hg
  exact h _ (Subgroup.mem_map_of_mem _ hg)

noncomputable def names : Names n where
  same := T.same
  equiv := by
    constructor
    · intro p
      exact (T.same_iff _ _).mpr ⟨rfl,fun _ _ => Iff.rfl⟩
    · intro p q hp
      obtain ⟨he,hw⟩ := (T.same_iff p q).mp hp
      apply (T.same_iff q p).mpr
      rw [he]
      exact ⟨rfl,fun w h => (hw w h).symm⟩
    intro p q r hp hq
    obtain ⟨he,hw⟩ := (T.same_iff p q).mp hp
    have hu := (T.same_iff q r).mp hq
    rw [he] at hu
    exact (T.same_iff p r).mpr ⟨hu.1,fun w h => (hw w h).trans (hu.2 w h)⟩

theorem names_owner (p : Fin n) : x.P.owner (T.names.name p) = x.P.owner p :=
  ((T.same_iff _ _).mp (T.names.related p)).1

theorem names_iff (i : Fin k) (p q : Fin n) (hp : x.P.owner p = i) (hq : x.P.owner q = i) :
    T.names.name p = T.names.name q ↔
      ∀ w ∈ T.removed i, x.realize i w p = p ↔ x.realize i w q = q := by
  rw [T.names.name_iff]
  change T.same p q = true ↔ _
  rw [T.same_iff,hp,hq,eq_self,true_and]

end Presented.Cuts
end GI.Faithful.Linked
