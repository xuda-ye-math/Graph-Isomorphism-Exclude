module

public import GIReduce.Bound.Ordinary.Linked.Sift
public import GITheory.Bound.Linked.Independence

@[expose] public section

/-!
# A finite independence check on the supplied action

Each trial recovers a supported correction from the stabilizer
chain. Its action is then checked on the requested fiber.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)

def test : Bool :=
  (List.finRange k).all fun i => (t.lift t.generators).kernel.all fun g =>
    (t.points i).all fun x => decide (t.S.points.act x (t.adjust i g) = t.S.points.act x g)

theorem test_iff : t.test = true ↔ t.S.Independent := by
  simp only [test,List.all_eq_true,List.mem_finRange,forall_true_left,decide_eq_true_eq,
    t.mem_points]
  constructor
  · intro h
    apply (t.S.independent_on _ t.kernel_eq).mpr
    exact fun i g hg => ⟨_,t.adjust_mem i g, fun x hx => (h i g hg x hx).symm⟩
  intro h i g hg x hx
  exact t.adjust_eq h i g (t.kernel_eq.le (Subgroup.subset_closure hg)) x hx

instance decidableIndependent : Decidable t.S.Independent :=
  decidable_of_iff _ t.test_iff

end GI.Faithful.Linked.Input
