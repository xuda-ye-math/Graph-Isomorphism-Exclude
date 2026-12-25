module

public import GITheory.FPT.Ledger
public import GIReduce.Abelian.Types.Ordinary.Mass
public import GITheory.Abelian.Types.Prices
public import GITheory.Abelian.Types.Active
public import GITheory.Abelian.Preliminary.Charges

@[expose] public section

/-!
# Genuine, uniformly priced factors on the actual principal request

The active branch excludes a trivial local action. Conjugacy
therefore makes every type image nontrivial. All factors admit the
same preliminary branch even after a restriction of the top.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Abelian.Preliminary

open GI.Height GI.Tasks

attribute [local instance] typeFintype

abbrev TypeGroup (a : q.Label F) := ↥(image a)

def typeLabel (a : q.Label F) : GI.Tasks.Label :=
  ⟨.vector,potential (q.TypeGroup F a),degree a⟩

def preliminaryLabel := label (q.TypeGroup F)

include ha in
theorem type_nontrivial (a : q.Label F) : Nontrivial (q.TypeGroup F a) :=
  active_image q.leaf.simple (q.local_active F ha).2 a

include ha in
theorem type_potential (a : q.Label F) : 0 ≤ potential (q.TypeGroup F a) := by
  have := q.type_nontrivial F ha a
  have hm : (1 : ℝ) ≤ GI.Height.mass (q.TypeGroup F a) := by
    exact_mod_cast GI.Height.mass.pos (q.TypeGroup F a)
  exact add_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hm)

theorem type_admissible (a : q.Label F) :
    Admissible (q.TypeGroup F a) (q.typeWeight F a) :=
  image_admissible (semisimple_normal q.leaf.simple _)
    (by rw [Nat.card_zmod]; exact Nat.le_pow_clog (by decide) _) a

theorem principal_charges {c : ℕ} (bound : Simple.OuterOrder.{0} c) (hc : c ≤ GI.CFSG.Scale.window) :
    ((∀ a, ¬ success (q.TypeGroup F a)) ∧ Cheap (q.TypeGroup F) (q.typeWeight F)) ∨
    ∃ E : ∀ a, Subgroup (q.TypeGroup F a), ∃ _ : ∀ a, (E a).Characteristic,
      (∀ a, GI.Abelian.Heavy.Accept (E a)) ∧ Charges (q.typeWeight F) E :=
  direct_charges bound hc (q.type_admissible F) (image_iso q.leaf.simple)

end GI.Faithful.Ordinary.Elementary.Task
