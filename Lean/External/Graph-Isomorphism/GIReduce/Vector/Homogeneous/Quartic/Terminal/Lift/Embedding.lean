module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Basic

@[expose] public section

/-!
# Embedding a projected intersection into an ambient cover

A subgroup containing the whole invisible kernel contains every fiber
met by either embedded operand. The auxiliary factor and the outer
permutation are unchanged. Inverting the group embedding uses paired
stabilizer chains on the two numbered presentations.
-/

namespace GI.Vector.Homogeneous.Terminal.Lift

open GI.Faithful GI.Tables

variable {G H L : Type} [Group G] [Group H] [Group L] {k s : ℕ}
    (R : Numbered k s G) (T : Numbered k s H) (i : G →* H) (μ : H →* L)

def back : H → G := Lifts.preimage R.action T.action i R.gens

theorem inverse (hi : Function.Injective i) : Function.LeftInverse (back R T i) i := by
  intro x
  apply hi
  apply (Lifts.preimage_spec R.action T.action R.injective T.injective i R.gens (i x) _).2
  rw [R.generated]
  exact ⟨x, Subgroup.mem_top _, rfl⟩

variable (w : Tables.Question k G)

def send := Wreath.map (Fin w.problem.q) (i.prodMap (MonoidHom.id w.extra.group))

abbrev rebase : Tables.Question k H where
  extra := w.extra
  problem := ⟨w.problem.q, w.problem.positive, w.problem.short,
    w.problem.left.project (send i w), w.problem.right.project (send i w)⟩

def read (x : (rebase i w).problem.Source) : w.problem.Source :=
  ⟨fun j => (back R T i (x.base j).1, (x.base j).2), x.outer⟩

theorem inverse_wreath (hi : Function.Injective i) :
    Function.LeftInverse (read R T i w) (send i w) := by
  intro x
  exact Wreath.ext (funext fun j => Prod.ext (inverse R T i hi (x.base j).1) rfl) rfl

theorem project (a : GeneratorCoset w.problem.Source) :
    ((a.project (send i w)).project (projection μ (rebase i w))).solutions =
      (a.project (projection (μ.comp i) w)).solutions := by
  rw [GeneratorCoset.project_correct, GeneratorCoset.project_correct,
    GeneratorCoset.project_correct, Set.image_image]
  rfl

theorem kernel (hf : μ.ker ≤ i.range) :
    (projection μ (rebase i w)).ker ≤ (send i w).range := by
  intro y hy
  have h := (Wreath.map_kernel _ _).mp hy
  have each (j : Fin w.problem.q) : (y.base j).1 ∈ i.range := by
    apply hf
    exact MonoidHom.mem_ker.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp (h.1 j)))
  choose g hg using each
  exact ⟨⟨fun j => (g j, (y.base j).2), y.outer⟩,
    Wreath.ext (funext fun j => Prod.ext (hg j) rfl) rfl⟩

theorem inside (hf : μ.ker ≤ i.range) (z : (rebase i w).Reply)
    (hz : Projected s μ (rebase i w) z) :
    (GeneratorCoset.interpret z).solutions ⊆ Set.range (send i w) := by
  intro y hy
  rw [hz.1] at hy
  have h : projection μ (rebase i w) y ∈
      ((w.problem.left.project (send i w)).project (projection μ (rebase i w))).solutions := hy.1
  rw [GeneratorCoset.project_correct, GeneratorCoset.project_correct] at h
  obtain ⟨_, ⟨x, _, rfl⟩, he⟩ := h
  have hk : y * (send i w x)⁻¹ ∈ (projection μ (rebase i w)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  have hr := (send i w).range.mul_mem (kernel i μ w hf hk)
    (show send i w x ∈ (send i w).range from ⟨x,rfl⟩)
  rw [inv_mul_cancel_right] at hr
  exact hr

end GI.Vector.Homogeneous.Terminal.Lift
