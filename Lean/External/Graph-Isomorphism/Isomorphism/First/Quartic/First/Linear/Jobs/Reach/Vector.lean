module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Homogeneous

@[expose] public section

/-!
# Every vector entry point preserves the attachment condition

Zero cases return before any recursive call. On a nonzero pair the
homogeneous result applies without changing the callback.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration.Prepared

open GI.Bound GI.Tasks GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {q : Rules} {hd : 5 ≤ d}

variable (S : Core t hd k) (price : Mixed.Budget t e) (grants : Reserve.Grants t find q j)
    (search : Search R t e find) (terminal : Terminal R t e)

variable {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (hn : N.Bounds (vectorSize t j)) (hr : A.roots.length ≤ (vectorSize t j)^12)
    (path : Mixed.Reached R e A.profile) (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e (family R t e hd k)).Node)
    (go : Mixed.Respond R t e (family R t e hd k) z)
    (hl : (Mixed.family R e (family R t e hd k)).label z = A.profile.label)
    (hm : (Mixed.family R e (family R t e hd k)).mass z = A.profile.mass)

theorem transport_meets (x y : N.V) (finish : N.Raw → (Mixed.family R e (family R t e hd k)).Reply z)
    (sound : ∀ a, answers a = A.denote ⁻¹' {g | A.linear.act g x = y} →
      Tables.Compact (Fintype.card P) a → (Mixed.family R e (family R t e hd k)).Good z (finish a))
    (f : R.ShortAnswers t.rules) (honest : Honest go f) :
    Mixed.Meets (family R t e hd k) z (admissibleJob R t e hd k) ((Transport.solve z go
      (homogeneous S price grants search terminal) N A hn hr path localMass hl hm x y finish sound).visits f) := by
  by_cases hz : x = 0 ∨ y = 0
  · simp only [Transport.solve,dite_eq_left hz]
    exact Mixed.meets_nil
  · simp only [Transport.solve,dite_eq_right hz]
    apply homogeneous_meets
    exact honest

variable (L : Linear R t hd k)

set_option maxHeartbeats 500000 in
theorem comparison_meets (a : L.Label) (x y : L.Vector a)
    (h : L.reached (e := e) (.compare a x y))
    (go : L.respond (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) (.compare a x y) h) (f : R.ShortAnswers t.rules) (honest : Honest go f) :
    Mixed.Meets (family R t e hd k) (L.address (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) (.compare a x y) h)
      (admissibleJob R t e hd k) ((L.comparison _ (homogeneous S price grants search terminal) a x y h go).visits f) := by
  unfold Linear.comparison
  apply transport_meets
  exact honest

set_option maxHeartbeats 500000 in
theorem probe_meets (a : L.Label) (h : L.reached (e := e) (.probe a))
    (go : L.respond (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) (.probe a) h) (f : R.ShortAnswers t.rules) (honest : Honest go f) :
    Mixed.Meets (family R t e hd k) (L.address (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) (.probe a) h)
      (admissibleJob R t e hd k) ((L.probe _ (homogeneous S price grants search terminal) a h go).visits f) := by
  unfold Linear.probe
  apply transport_meets
  exact honest

end GI.Faithful.Ordinary.Frame.Enumeration.Prepared
