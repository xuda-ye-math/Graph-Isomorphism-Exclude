module

public import GIReduce.Algebra.Finite.Scalar.Carries
public import GIReduce.Vector.Affine.Correction

@[expose] public section

/-!
# The pure-translation branch on the original permutation cover

No enumeration of the module or of the group is needed. The
additive pullback uses the separating tests already supplied
with the module. Output generation uses one correction per
original generator and one more for the requested target.
-/

namespace GI.Vector.Affine.Job

open GI.FiniteAlgebra Transport Dispatch.Result

universe u v w
variable {p d : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P d} (x : Job N)

def finish (out : Option (GeneratorCoset N.G)) (h : answers out = x.solutions) : x.Reply :=
  let r := leaf (extra := 0) out h
  let a := r.shorten N.π N.points N.faithful N.full
  ⟨a.answer,a.correct,fun _ => r.short N.π N.points N.faithful N.full⟩

def constant (h : ∀ g, x.f g = 0) : x.Reply := by
  letI := N.coords.decEq
  by_cases ht : x.target = 0
  · refine x.finish (some ⟨N.gens,1⟩) ?_
    ext g
    change g * 1⁻¹ ∈ listGroup N.gens ↔ x.f g = x.target
    rw [N.generated,h,ht]
    exact iff_of_true (Subgroup.mem_top _) rfl
  · refine x.finish none ?_
    ext g
    change False ↔ x.f g = x.target
    rw [h]
    exact iff_of_false id (Ne.symm ht)

variable (J : Subgroup N.G) (hj : Kills N.action J)
    (s : List N.G) (hs : listGroup s = J)

def translations (v : N.V) : Option (GeneratorCoset J) :=
  additiveFiber N.coords (N.π.comap J.subtype) N.points (asMembers J s hs)
    (fun g => x.f g.val) v

include hj in
theorem translations_exact (v : N.V) :
    answers (x.translations J s hs v) = {g | x.f g.val = v} :=
  additiveFiber_exact _ _ _ _ _ _ (fun _ _ he => Subtype.ext (N.faithful he)) N.full
    (asMembers_generated _ _ hs)
    (fun g h => translated N.action x.f x.cocycle J hj g.val h.property)

def byTranslations [J.Normal] (h : Kills N.action J) (hi : N.action.Simple)
    {n : N.G} (hn : n ∈ J) (hne : x.f n ≠ 0) : x.Reply :=
  x.finish (Correction.full x.f N.gens (x.translations J s hs) x.target)
    (Correction.full_exact N.action x.f x.cocycle h N.gens N.generated _
      (x.translations_exact J h s hs)
      (full N.action x.f x.cocycle J h hi hn hne) x.target)

end GI.Vector.Affine.Job
