module

public import GITheory.Group.Services.Search.Containment
public import GITheory.Group.Services.Search.Recover
public import GITheory.Group.Services.Search.Probe

@[expose] public section

/-!
# Recovering generators from a point stabilizer

Only the single recursive call on a point stabilizer is needed. The
normal closure of its output, one derived group and one centralizer
search suffice for all branches.
-/

namespace GI.Service.Domain

open Subgroup

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) {n : ℕ} (x : X) (A : Piece (D.ρ.stabilizer x) n)

def recover : List G :=
  let J := D.grow s A
  if A.abelian then NormalList.bracket D.ρ D.points s J J
  else
    let E := D.restrict (D.ρ.stabilizer x)
    match E.outside (D.stab J x) A.gens with
    | none => J
    | some g =>
      match E.centralize A.gens g with
      | none => J
      | some (_,y) => D.normal s [y.val]

variable (hs : listGroup s = ⊤) (hp : D.ρ.Primitive) (hd : Dense D.ρ)

include hs hp hd

theorem recover_eq {N : Subgroup G} [N.Normal] (hn : MinimalNormal N) :
    listGroup (D.recover s x A) = N := by
  have he := D.grow_eq hs A
  have : (listGroup (D.grow s A)).Normal := he.symm ▸ inferInstanceAs (hull A.sub).Normal
  unfold recover
  dsimp only
  split
  · next ha =>
    rw [NormalList.bracket_correct _ _ _ D.faithful D.covers hs,he]
    exact hd.derived_eq hp D.faithful hn A.ne (A.abelian_iff.mp ha)
  next ha =>
    have hna := mt A.abelian_iff.mpr ha
    have hm := A.kind.resolve_left hna
    let E := D.restrict (D.ρ.stabilizer x)
    split
    · next hf =>
      have hl := E.outside_none _ _ hf
      rw [D.stab_eq,he,A.generated] at hl
      exact he.trans (by_contra fun hj => hd.proper hp D.faithful hn hm hj hl)
    next g hf =>
      have hg := E.outside_some _ _ hf
      rw [D.stab_eq,he,A.generated] at hg
      split
      · next hc =>
        rw [he]
        by_contra hj
        obtain ⟨y,hy,ht⟩ := hd.solve hp D.faithful hn hm hj g hg.1
        have hi := E.centralize_iff A.gens g y
        rw [A.generated,hc] at hi
        exact hi.mpr ⟨ht,hy⟩
      next l y hc =>
        have hi := E.centralize_iff A.gens g y
        rw [A.generated,hc] at hi
        obtain ⟨ht,hy⟩ := hi.mp (mem_rightSet_self (listGroup l) y)
        have hp' := ((hull A.sub).subgroupOf (D.ρ.stabilizer x)).mul_mem
          (into_hull _ ht) hg.1
        rw [inv_mul_cancel_right] at hp'
        rw [D.normal_singleton _ hs]
        apply hd.closure_eq hp D.faithful hn (hd.recover hp D.faithful hn hm hna hp' hy)
        intro h
        have h₁ : y = 1 := Subtype.ext h
        rw [h₁,one_mul,inv_mem_iff] at ht
        exact hg.2 ht

def densePiece [Nontrivial G] : Piece G (Fintype.card X) :=
  D.certified (D.recover s x A) (by
    have : Finite G := Finite.of_injective _ D.faithful
    obtain ⟨N,hN,_,hn⟩ := exists_minimalNormal (⊤ : Subgroup G) top_ne_bot
    exact ⟨N,hN,D.recover_eq s x A hs hp hd hn,hn⟩)

end GI.Service.Domain
