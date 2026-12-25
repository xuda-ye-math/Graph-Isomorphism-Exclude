module

public import GIReduce.Algebra.Finite.Cost.Bounds.Main

@[expose] public section

/-!
# An affine schedule with bounded generator inputs

When the quotient succeeds, compression of its actual answer supplies
the generator bound needed on the submodule. No subspace row lists
are carried by an affine job.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P} {c : Capacity P}

def affinePolicy (T : Rates.{u,v} p c) (D : ℕ) :
    Schedule (Affine.engine.{u,v} p P D) T 0 where
  valid _ _ := True
  shift _ _ _ _ _ := trivial
  zero _ _ _ := rfl
  scalar _ _ _ := rfl
  fees _ x hs _ _ e := T.affine e x hs
  split N x _ C a b low high h _ e _ hc fee l u := by
    change Report _ (Affine.split x C a b low high).work (h+1)
    let z := high .all (Affine.onQuotient x C)
    let t := u .all (Affine.onQuotient x C) ((e.upper C).weaken (Nat.le_succ _)) trivial
    unfold Affine.split
    cases hz : z.answer with
    | none =>
      erw [cases_none hz,along hz]
      exact t.report.visit (plus fee (free _))
    | some v =>
      erw [cases_some hz,along hz]
      have hv : v.solutions = (Affine.onQuotient x C).solutions := by
        have he := z.correct
        rw [hz] at he
        exact he
      let r := l (.inside v.generators) (Affine.residual x C v hv)
        (((e.lower C hc).restrict v.generators (t.short v hz)).weaken (Nat.le_succ _)) trivial
      let f := T.cut e (free _) (free _) false _
        (shifted_short (listGroup v.generators).subtype v.rep r.short)
      exact (r.report.join t.report).visit (plus fee f)

theorem positive_short {D extra : ℕ} (E : Engine.{u,v} p P D extra)
    (x : E.Job N) (hn : 0 < N.dimension) (hd : N.dimension ≤ D) :
    Short P (E.positive (effective p P) N x hn hd) := by
  rw [Engine.positive]
  exact shortened _

omit [DecidableEq P] [Fintype P] in
theorem relax_short {G : Type*} [Group G] {S : Set G} {a b extra : ℕ}
    (r : Result S extra a) (h : a ≤ b) : Short P (r.relax h) ↔ Short P r := Iff.rfl

theorem solve_short {D extra : ℕ} (E : Engine.{u,v} p P D extra) (x : E.Job N)
    (hd : N.dimension ≤ D) (hz : ∀ hn, Short P (E.zero N x hn)) :
    Short P (E.solve (effective p P) N x hd) := by
  rw [Engine.solve]
  split
  · rename_i hn
    rw [relax_short]
    exact positive_short E x hn hd
  · rename_i hn
    rw [relax_short]
    exact hz (Nat.eq_zero_of_not_pos hn)

theorem affine_short (x : Affine N) (hs : N.gens.length ≤ Nat.card P * Nat.card P) :
    Short P (x.solve (effective p P)) := by
  refine solve_short (Affine.engine p P N.dimension) (N := N) x le_rfl ?_
  intro h z hz
  change some (⟨N.gens,1⟩ : GeneratorCoset N.G) = some z at hz
  cases hz
  exact hs

def affineBy (T : Rates.{u,v} p c) (x : Affine N) (e : Fits c N (4*N.dimension+2)) :
    Report T.total (x.solve (effective p P)).work (4*N.dimension+2) :=
  (affinePolicy T N.dimension).solve N x le_rfl e trivial

def affineLedger (x : Affine N) (e : Fits c N (4*N.dimension+2)) :
    Report (localLimit p c) (x.solve (effective p P)).work (4*N.dimension+2) :=
  affineBy (Rates.rows p c) x e

theorem affineLedger_bound (x : Affine N) (e : Fits c N (4*N.dimension+2)) :
    (affineLedger x e).charge ≤ (N.dimension+1)^30 * (4*N.dimension+2) * localLimit p c :=
  (affineLedger x e).charge_bound.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (x.solve_work _)))

end GI.FiniteAlgebra.Dispatch.Cost
