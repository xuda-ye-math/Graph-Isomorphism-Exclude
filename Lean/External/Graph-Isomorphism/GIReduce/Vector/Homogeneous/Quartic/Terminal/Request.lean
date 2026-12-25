module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Cover

@[expose] public section

/-!
# Sending full preimages to the terminal top

The same hidden group is added independently at each wreath position.
The auxiliary factor and the outer block permutation stay visible.
All lists are computed in the original permutation presentation.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables GI.Faithful.Ordinary

variable {G L : Type} [Group G] [Group L] {k s d : ℕ}
    {R : Numbered k s G} {μ : G →* L}

def projection (μ : G →* L) (w : Tables.Question k G) :=
  Wreath.map (Fin w.problem.q) (μ.prodMap (MonoidHom.id w.extra.group))

def Full (μ : G →* L) (w : Tables.Question k G) : Prop :=
  (projection μ w).ker ≤ listGroup w.problem.left.generators ∧
  (projection μ w).ker ≤ listGroup w.problem.right.generators

structure Small (d : ℕ) (w : Tables.Question k G) : Prop where
  blocks : w.problem.q ≤ d
  extra : GammaHat d w.extra.group

def auxiliary (w : Tables.Question k G) (h : Small d w) : LocalBase d where
  degree := w.extra.degree
  group := w.extra.group
  classBound := h.extra
  gens := w.extra.gens
  generated := w.extra.generated

namespace Hint

variable (H : Hint d R μ) (w : Tables.Question k G)

def letters : List w.problem.Source :=
  Wreath.kerGenerators w.problem.q (productGenerators (Fibers.compress R H.relations) [])

theorem letters_spec : listGroup (H.letters w) = (projection μ w).ker := by
  apply Wreath.kerGenerators_exact
  rw [listGroup_product,Fibers.compress_exact,H.invisible]
  have he : listGroup ([] : List w.extra.group) = ⊥ := by simp [listGroup]
  rw [he]
  apply Subgroup.ext
  intro g
  change g.1 ∈ μ.ker ∧ g.2 ∈ (⊥ : Subgroup w.extra.group) ↔ (μ g.1,g.2) = (1,1)
  rw [Subgroup.mem_bot,Prod.mk.injEq,MonoidHom.mem_ker]

def saturate (a : GeneratorCoset w.problem.Source) : GeneratorCoset w.problem.Source :=
  ⟨a.generators ++ H.letters w,a.rep⟩

theorem saturate_spec (a : GeneratorCoset w.problem.Source) :
    (H.saturate w a).solutions = (projection μ w) ⁻¹' (a.project (projection μ w)).solutions := by
  rw [GeneratorCoset.solutions,GeneratorCoset.solutions,GeneratorCoset.project,saturate]
  simp only [listGroup_append,H.letters_spec,listGroup_map,lift_coset,Subgroup.comap_map_eq]

theorem saturate_exact (a : GeneratorCoset w.problem.Source)
    (h : (projection μ w).ker ≤ listGroup a.generators) :
    (H.saturate w a).solutions = a.solutions := by
  change RightSet (listGroup (a.generators ++ H.letters w)) a.rep = _
  rw [listGroup_append,H.letters_spec,sup_eq_left.mpr h]
  rfl

def send (a : GeneratorCoset w.problem.Source) :=
  (H.saturate w a).project (Table.forward R w)

theorem send_full (a : GeneratorCoset w.problem.Source) :
    (Wreath.map (Fin w.problem.q) (H.cover.project.prodMap (MonoidHom.id w.extra.group))).ker ≤
      listGroup (H.send w a).generators := by
  simp only [send,GeneratorCoset.project,saturate,listGroup_map,listGroup_append,H.letters_spec]
  intro x hx
  obtain ⟨hb,ho⟩ := (Wreath.map_kernel _ _).mp hx
  refine ⟨Table.backward R w x,Subgroup.mem_sup_right ?_,?_⟩
  · apply (Wreath.map_kernel _ _).mpr
    refine ⟨fun i => ?_,ho⟩
    have hu : (x.base i).1 ∈ H.cover.project.ker :=
      MonoidHom.mem_ker.mpr (congrArg Prod.fst (hb i))
    rw [H.cover.ker_project] at hu
    exact Prod.ext (show μ (R.equiv.symm (x.base i).1) = 1 from hu)
      (congrArg (@Prod.snd H.cover.denote w.extra.group) (hb i))
  refine Wreath.ext ?_ rfl
  funext i
  exact Prod.ext (R.equiv.apply_symm_apply _) rfl

def request (h : Small d w) : Short d where
  J := H.top
  B := auxiliary w h
  q := w.problem.q
  positive := w.problem.positive
  short := h.blocks
  left := H.send w w.problem.left
  right := H.send w w.problem.right
  left_full := H.send_full w _
  right_full := H.send_full w _

end Hint
end GI.Vector.Homogeneous.Terminal
