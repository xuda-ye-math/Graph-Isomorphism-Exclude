module

public import GITheory.Auxiliary.SingleExponential.Forest.Support

@[expose] public section

/-!
# Repeated normalization on the original letters

All branches use the same bank. The loop only stops when every aligned
class is narrow, small enough, and independent of its complement.
Consequently arbitrary supplied cuts can be interleaved without
restarting the cost estimate.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)}

def Normalized (T : Tree X) (H : Subgroup (Perm X)) : Prop :=
  ∃ R : T.Crown H, ∀ u, R.Thin u ∧ 12 * (R.area u).card ≤ Fintype.card X ∧
    Independent H (R.area u)

structure Finished (T : Tree X) (H : Subgroup (Perm X)) : Prop where
  crown : T.Crown H
  thin : ∀ u, crown.Thin u
  small : ∀ u, 12 * (crown.area u).card ≤ Fintype.card X
  full : ∀ u, (crown.fibers u (thin u)).next = ⊤

theorem Finished.normalized (h : T.Finished H) : T.Normalized H :=
  ⟨h.crown,fun u => ⟨h.thin u,h.small u,h.crown.independent h.thin h.full u⟩⟩

theorem advance (ha : H ≤ T.aut) (hn : ¬T.Finished H) :
    ∃ U K, T.Step H U K ∧ U.bank K < T.bank H := by
  by_cases hr : T.Reduced H
  · let R : T.Crown H := ⟨ha,hr⟩
    by_cases ht : ∀ u, R.Thin u
    · by_cases hs : ∀ u, 12 * (R.area u).card ≤ Fintype.card X
      · have h : ¬∀ u, (R.fibers u (ht u)).next = ⊤ := fun hf => hn ⟨R,ht,hs,hf⟩
        obtain ⟨u,hu⟩ := not_forall.mp h
        exact ⟨T,_,R.narrow_step u (ht u) hu⟩
      push Not at hs
      obtain ⟨u,hu⟩ := hs
      exact R.support_step u hu.le
    push Not at ht
    obtain ⟨u,hu⟩ := ht
    exact ⟨_,_,R.broad_step u hu⟩
  exact local_step ha hr

theorem finish {T : Tree X} {H : Subgroup (Perm X)} (ha : H ≤ T.aut) :
    ∃ U K, T.Step H U K ∧ U.Finished K := by
  by_cases hn : T.Finished H
  · exact ⟨_,_,(Refines.cut _ le_rfl).relabel ha,hn⟩
  obtain ⟨U,K,hk,hd⟩ := advance ha hn
  obtain ⟨V,L,hl,hv⟩ := finish hk.valid
  exact ⟨_,_,hk.trans hl,hv⟩
termination_by T.bank H

theorem normalize (ha : H ≤ T.aut) : ∃ U K, T.Step H U K ∧ U.Normalized K := by
  obtain ⟨U,K,hk,hu⟩ := finish ha
  exact ⟨U,K,hk,hu.normalized⟩

theorem Path.normalize {U : Tree X} {K : Subgroup (Perm X)} {m : ℕ}
    (p : T.Path H U K m) (L : Subgroup (Perm X)) (h : L ≤ K) :
    ∃ V M, T.Path H V M (M.relIndex L * m) ∧ V.Normalized M ∧ M ≤ L ∧
      M.relIndex L * m ≤ 2 ^ (242 * Fintype.card X) := by
  obtain ⟨V,M,hm,hv⟩ := Tree.normalize (h.trans p.reserve.1)
  have pt := (p.cut h).paid hm
  exact ⟨V,M,pt,hv,hm.group,pt.bound⟩

end GI.Auxiliary.SingleExponential.Forest.Tree
