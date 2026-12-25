module

public import GIReduce.Vector.Affine.Search.Section
public import GIReduce.Vector.Affine.Translate
public import GITheory.Vector.Affine.Fixed

@[expose] public section

/-!
# Detecting the first visible subgroup using only generators

A normal subgroup on which the cocycle vanishes must act trivially
when the ambient module is simple and the cocycle nonprincipal.
Consequently one scan of the generator displacements detects a
silent section. A separate matrix test distinguishes translations.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra GI.Service Search

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,v} p P d)

namespace Frame

def domain [DecidableEq P] : Domain N.G P where
  ρ := N.π
  faithful := N.faithful
  points := N.points.dedup
  covers y := List.mem_dedup.mpr (N.full y)
  nodup := List.nodup_dedup _

def linearTest (s : List N.G) : Bool :=
  let _ := N.coords.decEq
  s.all fun g => N.coords.gens.all fun v => decide (N.action.act g v = v)

theorem linearTest_iff (s : List N.G) : N.linearTest s ↔ Kills N.action (listGroup s) := by
  simp only [linearTest,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro he
    have h : listGroup s ≤ N.action.left.ker := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      apply (N.action.left_eq_one g).mpr
      have hz := N.coords.zero_of_gens (N.action.act g - LinearMap.id)
        (fun v hv => sub_eq_zero.mpr (he g hg v hv))
      exact fun v => sub_eq_zero.mp (hz v)
    exact fun g hg => (N.action.left_eq_one g).mp (h hg)
  · exact fun h g hg v _ => h g (Subgroup.subset_closure hg) v

end Frame

namespace Job

variable {N} (x : Job N) (U : Node N.G (Fintype.card P))

def visible :=
  let _ := N.coords.decEq
  U.gens.find? fun g => decide (x.f g ≠ 0)

theorem visible_some {g : N.G} (h : x.visible U = some g) :
    g ∈ U.group ∧ x.f g ≠ 0 := by
  have he := List.find?_some h
  simp only [decide_eq_true_eq] at he
  exact ⟨U.generated ▸ (show g ∈ listGroup U.gens from
    Subgroup.subset_closure (List.mem_of_find?_eq_some h)),he⟩

theorem visible_none (h : x.visible U = none) : ∀ g ∈ U.group, x.f g = 0 := by
  have ht : listGroup U.gens ≤ N.action.cocycleKernel x.f x.cocycle := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    have he := List.find?_eq_none.mp h g hg
    simp only [decide_eq_true_eq,not_not] at he
    exact he
  rw [U.generated] at ht
  exact fun _ hg => ht hg

theorem silent (hi : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (h : x.visible U = none) : Silent N.action x.f U.group := by
  have he := x.visible_none U h
  refine ⟨?_,he⟩
  by_contra ha
  apply hn
  apply normal N.action x.f x.cocycle U.group (noFixed hi ha)
  exact ⟨0,fun g hg => by rw [map_zero,sub_zero,he g hg]⟩

theorem proper (hn : ¬ Principal N.action x.f)
    (h : Silent N.action x.f U.group) : U.group ≠ ⊤ := by
  intro ht
  exact hn ⟨0,fun g => by rw [map_zero,sub_zero,h.2 g (ht.ge (Subgroup.mem_top _))]⟩

end Job
end GI.Vector.Affine
