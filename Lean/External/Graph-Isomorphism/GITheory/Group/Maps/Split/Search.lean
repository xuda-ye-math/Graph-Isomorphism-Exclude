module

public import GITheory.Group.Maps.Split.Schreier

@[expose] public section

/-!
# Preserving split pairs in the search for missing generators

The remaining right points separate the right action of the current
stabilizer. Once the search reaches the left domain, every element in
the current subgroup therefore has trivial right coordinate.
-/

namespace GI.Paired.Split

open GI.Sift

variable {G H X Y : Type*} [Group G] [Group H] {f : H →* G}
  {s c : List (G × H)} {p r : G × H} {K : Subgroup (G × H)}
  {y : Y} {ys : List Y} {rest : List (X ⊕ Y)}
  {ρ : RightAction G X} {σ : RightAction H Y}

/-- Separation of the second projection using only the remaining right points. -/
def RightBase (σ : RightAction H Y) (ys : List Y) (K : Subgroup (G × H)) : Prop :=
  ∀ p ∈ K, (∀ y ∈ ys, σ.act y p.2 = y) → p.2 = 1

theorem RightBase.tail (hy : RightBase σ (y :: ys) K) :
    RightBase σ ys (K ⊓ (action ρ σ).stabilizer (.inr y)) := by
  intro p hp h
  apply hy p hp.1
  exact List.forall_mem_cons.mpr ⟨Sum.inr.inj hp.2,h⟩

theorem RightBase.mono {L : Subgroup (G × H)} (hy : RightBase σ ys K) (hl : L ≤ K) :
    RightBase σ ys L :=
  fun p hp => hy p (hl hp)

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem missing_split (hs : Split f s) (hp : p.1 = f p.2 ∨ p.2 = 1)
    (hb : IsBase (action ρ σ) (ys.map Sum.inr ++ rest) K) (hy : RightBase σ ys K)
    (hk : listGroup s ≤ K) (hg : p ∈ K)
    (he : missing (action ρ σ) (ys.map Sum.inr ++ rest) s p = some r) :
    r.1 = f r.2 ∨ r.2 = 1 := by
  induction ys generalizing s p K with
  | nil =>
    have h := missing_spec _ hb hk hg
    rw [he] at h
    exact Or.inr (hy r h.1 (by simp))
  | cons y ys ih =>
    rw [List.map_cons,List.cons_append] at hb he
    simp only [missing] at he
    split at he
    · rename_i heq
      have hl := (fixing_le (action ρ σ) (.inr y) s).trans (inf_le_inf hk le_rfl)
      refine ih (hs.fixing_split ρ σ y) (hs.split_residual ρ σ y hp) hb.tail hy.tail hl ?_ he
      refine ⟨K.mul_mem hg (K.inv_mem (hk (representative_inside _ _ _ _))),?_⟩
      change (action ρ σ).act (.inr y)
        (residual (action ρ σ) (.inr y) (orbitReps (action ρ σ) (.inr y) s) p) = .inr y
      rw [residual,RightAction.act_mul]
      exact ((action ρ σ).act_eq_iff _ _ _).mp heq
    · obtain rfl := Option.some.inj he
      exact hp

theorem scan_split (hs : Split f s) (hc : Split f c)
    (hb : IsBase (action ρ σ) (ys.map Sum.inr ++ rest) K) (hy : RightBase σ ys K)
    (hk : listGroup s ≤ K) (hl : listGroup c ≤ K)
    (he : scan (action ρ σ) (ys.map Sum.inr ++ rest) s c = some r) :
    r.1 = f r.2 ∨ r.2 = 1 := by
  obtain ⟨l,p,t,heq,hm,_⟩ := List.findSome?_eq_some_iff.mp he
  have hp : p ∈ c := heq.symm ▸ List.mem_append_right _ List.mem_cons_self
  exact hs.missing_split (hc p hp) hb hy hk (hl (Subgroup.subset_closure hp)) hm

end GI.Paired.Split
