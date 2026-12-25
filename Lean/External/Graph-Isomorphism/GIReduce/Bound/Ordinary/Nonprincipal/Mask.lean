module

public import GIReduce.Bound.Ordinary.Nonprincipal.Fragment
public import GIReduce.Abelian.Types.PrincipalClip

@[expose] public section

/-!
# Masking and size estimates on an actual preliminary input

Sift the chart image of the independent copies, then retain the
requested orbit coordinates. The row kernels agree with the affine
kernels. This makes the masked image independent of the chosen lift.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Abelian.Preliminary GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Bound GI.Tables

def orbitClip :=
  Masking.restrict (q.orbitRows F w).separately (q.orbitAction F w) (List.finRange _)
    (asMembers (q.Γ F) (q.gamma F) rfl)

theorem orbit_clips :
    Clips (q.orbitInterpret F w hn) (q.orbitStructure F w hn).top
      (q.orbitStructure F w hn).product (q.orbitClip F w) :=
  (q.orbitStructure F w hn).clips (asMembers (q.Γ F) (q.gamma F) rfl) (q.orbitAction F w)
    (List.finRange _) (w.orbitChart_kernel (q.gamma F) (q.orbitBase F w) (q.orbitProjection F)
      (q.top F).range.subtype (q.top F).range.subtype_injective q.leaf.simple hn).le
    List.mem_finRange (asMembers_generated _ _ _)

theorem orbitFits_iff (y : q.OrbitQuestion F w) :
    q.OrbitFits F w y ↔ q.OrbitSizes F w y := by
  unfold OrbitSizes
  simp only [Job.Seed.orbitListBound,Nat.card_eq_fintype_card]
  rfl

theorem orbit_chart_packet {n : ℕ} (he : F.Exact) (y : q.OrbitQuestion F w) (hy : q.OrbitFits F w y)
    (hn' : (q.orbitCounts F w).width ≤ n) :
    q.orbitDegree F w ≤ n ∧ (q.orbitChartInput F w hn he).gens.length ≤ n^3 ∧
    y.first.length ≤ n^8 ∧ y.second.generators.length ≤ n^7 := by
  obtain ⟨h₂,_,_,hr,hg,hk,hc⟩ := (q.orbitCounts F w).bounds
  obtain ⟨hR,hL,_⟩ := (q.orbitCounts F w).lists
  rw [q.orbitChartInput_length]
  exact ⟨hc.trans hn',
    (Size.plus h₂ (Size.one hg) (Size.mul (Size.one hr) (Size.one hk))).trans
      (Nat.pow_le_pow_left hn' _),
    hy.1.trans (hL.trans (Nat.pow_le_pow_left hn' _)),
    hy.2.trans (hR.trans (Nat.pow_le_pow_left hn' _))⟩

end GI.Faithful.Ordinary.Elementary.Task
