module

public import GITheory.Bound.Linked.Stabilizer
public import GITheory.Bound.Linked.Localize

@[expose] public section

/-!
# Uniform order bounds during a rooted descent

For a nonempty part choose one row it owns. Its controls force
silence on that part, hence on every row it owns. In particular,
the point count is bounded per row, independent of the length of
the linked component.
-/

namespace GI.Faithful.Linked

variable {G Q I X P C : Type*} [Group G] [Group Q] {S : System G Q I X}
    {A : Parts S.rows P} {i : I} {r : ℕ} {a : X → C}
    {H : Subgroup (S.isotropy i)} {m : ℕ}

def System.Controlled (S : System G Q I X) (m : ℕ) : Prop :=
  ∀ j, ∃ t ≤ m, ∃ u : Fin t → X, S.Controls j u

theorem System.Controlled.log [Finite Q] [Finite X] (hc : S.Controlled m)
    (j : I) [DecidablePred (· ∈ S.fiber j)] :
    Nat.clog 2 (Nat.card (S.focused j).toPerm.range) ≤
      Nat.clog 2 (Nat.card Q) + m * Nat.clog 2 (Nat.card X) := by
  obtain ⟨t,ht,u,h⟩ := hc j
  apply (h.log _ _ _).trans
  simpa only [Nat.card_fin] using
    (Nat.add_le_add_left (Nat.mul_le_mul_right (Nat.clog 2 (Nat.card X)) ht)
      (Nat.clog 2 (Nat.card Q)))

variable [DecidablePred (· ∈ S.fiber i)]

theorem System.Controlled.root_log [Finite Q] [Finite X] (hc : S.Controlled m)
    (H : Subgroup (S.isotropy i)) :
    Nat.clog 2 (Nat.card (S.Tags i H)) ≤
      Nat.clog 2 (Nat.card Q) + m * Nat.clog 2 (Nat.card X) := by
  obtain ⟨t,ht,u,h⟩ := hc i
  apply (h.tags_log _ _ _ _).trans
  simpa only [Nat.card_fin] using
    (Nat.add_le_add_left (Nat.mul_le_mul_right (Nat.clog 2 (Nat.card X)) ht)
      (Nat.clog 2 (Nat.card Q)))

variable [DecidableEq P] [Fintype I]

theorem Linkage.stage_controlled (L : Linkage (S := S) A a) (R : H ≤ A.stabilizer S i r a)
    (hc : S.Controlled m) : (A.stage S i r H).Controlled m := by
  intro p
  by_cases hp : ∃ j ∈ A.ball i (r+1), A.owner (A.ball i r) j = p
  · obtain ⟨j,_,rfl⟩ := hp
    obtain ⟨t,ht,u,hu⟩ := hc j
    refine ⟨t,ht,u,?_⟩
    intro g hg he
    have ht' := ((S.tags_ker i H g.val).mp hg).1
    have hj : g.val.val.val ∈ S.isotropy j := by
      change S.rows.act j (S.top g.val.val.val) = j
      rw [ht',S.rows.act_one]
    have hs := (L.trivial j _ ht').mpr (hu ⟨_,hj⟩ ht' he) _ (A.owner_meets (A.ball i r) j)
    have hf := ((S.tags_ker i H g.val).mp hg).2
    have ht := L.silent_ball i r ht' hf (A.preserved S i r a R g.val hf)
    rintro x ⟨l,hl,he',hx⟩
    refine (L.trivial l _ ht').mp ?_ x hx
    intro q hq
    rcases A.old_or_owner hl hq with ho | he
    · exact ht q ho
    rw [he,he']
    exact hs
  refine ⟨0,Nat.zero_le _,Fin.elim0,?_⟩
  rintro _ _ _ _ ⟨j,hj,he,_⟩
  exact (hp ⟨j,hj,he⟩).elim

theorem Linkage.stage_log [Finite Q] [Finite X] (L : Linkage (S := S) A a)
    (R : H ≤ A.stabilizer S i r a) (hc : S.Controlled m) (p : P)
    [DecidablePred (· ∈ (A.stage S i r H).fiber p)] :
    Nat.clog 2 (Nat.card ((A.stage S i r H).focused p).toPerm.range) ≤
      Nat.clog 2 (Nat.card Q) + m * Nat.clog 2 (Nat.card X) + m * Nat.clog 2 (Nat.card X) :=
  ((L.stage_controlled R hc).log p).trans (Nat.add_le_add_right (hc.root_log H) _)

end GI.Faithful.Linked
