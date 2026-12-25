module

public import GIReduce.Abelian.Heavy.Choose
public import GIReduce.Abelian.Heavy.Update
public import GITheory.Abelian.Heavy.Alternative
public import GITheory.Abelian.Heavy.Candidate

@[expose] public section

/-!
# The large-factor algorithm for a permutation quotient

The computational input is a faithful permutation domain, an ambient
generating list, and short generators of a normal denominator. No
operations on elements of the quotient are required. On success the
result is a short generating list for the full preimage of the unique
characteristic subgroup. Every projection with the given kernel yields
the same verdict.
-/

namespace GI.Abelian.Heavy.Compute

open GI.Height GI.Service GI.Vector.Affine.Search Subgroup Function

variable {G K X : Type} [Group G] [Group K] [Finite K] [Fintype X]
    [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (s : List G) (hs : listGroup s = ⊤) (A : Node G (Fintype.card X))

def run : Option (Node G (Fintype.card X)) :=
  match choose D s hs A with
  | none => none
  | some r =>
    let W := recover D s hs A r.lower r.upper (r.above.trans r.kind.strict.le)
    if test D A r.lower r.upper W s hs then some W else none

variable {π : G →* K} (onto : Surjective π) (ker : π.ker = A.group)
include onto ker

theorem sound {W : Node G (Fintype.card X)} (h : run D s hs A = some W) :
    let _ := W.normal.map π onto
    A.group ≤ W.group ∧ Accept (W.group.map π) := by
  have : Finite G := Finite.of_injective _ D.faithful
  unfold run at h
  split at h
  · contradiction
  · rename_i r he
    dsimp only at h
    split at h
    · rename_i ht
      cases h
      exact ⟨recover_above _ _ _ _ _ _ _,r.kind.sound onto ker r.above
        ((test_iff _ _ _ _ _ _ _).mp ht) (choose_heavy D s hs A onto ker he)⟩
    · contradiction

theorem complete {E : Subgroup K} [E.Normal] (accept : Accept E) :
    ∃ W, run D s hs A = some W ∧ W.group = E.comap π := by
  have : Finite G := Finite.of_injective _ D.faithful
  obtain ⟨r,he,pass⟩ := choose_complete D s hs A onto ker accept
  let W := recover D s hs A r.lower r.upper (r.above.trans r.kind.strict.le)
  have hw : W.group = E.comap π :=
    recover_eq D s hs A r.lower r.upper r.above r.kind
      (ker.ge.trans (π.ker_le_comap E)) pass
  have ht := (test_iff D A r.lower r.upper W s hs).mpr (hw.symm ▸ pass)
  refine ⟨W,?_,hw⟩
  rw [run,he]
  exact ite_eq_left ht

theorem correct (E : Subgroup K) [E.Normal] :
    Accept E ↔ ∃ W, run D s hs A = some W ∧ W.group = E.comap π := by
  refine ⟨complete D s hs A onto ker,?_⟩
  rintro ⟨W,hw,he⟩
  have := W.normal.map π onto
  have eq : W.group.map π = E := by rw [he,map_comap_eq_self_of_surjective onto]
  exact (accept_congr eq).mp (sound D s hs A onto ker hw).2

theorem none_iff : run D s hs A = none ↔ ∀ E : Subgroup K, ∀ _ : E.Normal, ¬ Accept E := by
  constructor
  · intro hn E _ h
    obtain ⟨_,he,_⟩ := complete D s hs A onto ker h
    cases hn.symm.trans he
  · intro h
    cases he : run D s hs A with
    | none => rfl
    | some W => exact (h _ (W.normal.map π onto) (sound D s hs A onto ker he).2).elim

theorem outcome {d b : ℕ} (bounds : Bounds K d b) (hd : 0 < d) :
    match run D s hs A with
    | none => mass K ≤ 3 * (Nat.log 2 d + b)
    | some W =>
      let E := W.group.map π
      ∃ _ : E.Characteristic, Accept E ∧ W.group = E.comap π ∧
        mass (K ⧸ E) + mass (center E) ≤ Nat.log 2 d + b := by
  cases he : run D s hs A with
  | none => exact bounds.rejected hd ((none_iff D s hs A onto ker).mp he)
  | some W =>
    have := W.normal.map π onto
    obtain ⟨ha,h⟩ := sound D s hs A onto ker he
    exact ⟨h.characteristic,h,(comap_map_eq_self (ker.le.trans ha)).symm,bounds.accepted hd h⟩

end GI.Abelian.Heavy.Compute
