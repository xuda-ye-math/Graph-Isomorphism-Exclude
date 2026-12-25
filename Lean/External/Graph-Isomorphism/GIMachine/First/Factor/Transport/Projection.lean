module

public import GIMachine.First.Factor.Columns
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Equality of full preimage lists before and after numbering

The kernel calculation acts on one group with two actions. The
individual lift calculation acts on a product. Both are transported
to the same paired column domain without changing any list order.
-/

namespace GI.RAM.First.Factor

open GI.Faithful GI.Tables GI.Tables.Fixed

variable {H P : Type} [Group H] [Group P] {s b d : ℕ}
    (D : Projection d s b H P)

def visible : H →* Column s b := D.base.action.prod (D.target.comp D.project)

def graph : H × P →* Column s b := D.base.action.prodMap D.target

theorem visible_injective : Function.Injective (visible D) := by
  intro x y eq
  exact D.base.injective (congrArg Prod.fst eq)

theorem kernel_transport :
    Sift.Transport ((RightAction.ofPerm D.base.action).sum
      (RightAction.ofPerm (D.target.comp D.project))) (action s b) (visible D) (Equiv.refl _) := by
  rintro (i | i) g <;> rfl

theorem graph_transport :
    Sift.Transport (Paired.action (RightAction.ofPerm D.base.action) (RightAction.ofPerm D.target))
      (action s b) (graph D) (Equiv.refl _) := by
  rintro (i | i) g <;> rfl

theorem kernel_eq :
    D.kernel.map (visible D) = kernel (D.base.gens.map (visible D)) := by
  have e := (kernel_transport D).fastPointwise (initial s b) (rest s b) D.base.gens
  simpa only [Equiv.coe_refl,List.map_id] using! e

theorem graph_eq :
    (Lifts.graphList D.project D.base.gens).map (graph D) = D.base.gens.map (visible D) := by
  rw [Lifts.graphList,List.map_map]
  rfl

def recovered (y : P) : H × P :=
  Sift.recover (Paired.action (RightAction.ofPerm D.base.action) (RightAction.ofPerm D.target))
    (initial s b) (rest s b) (Lifts.graphList D.project D.base.gens) (1,y)

theorem recovered_pair (y : P) : D.project (recovered D y).1 = (recovered D y).2 := by
  let ρ := RightAction.ofPerm D.base.action
  let σ := RightAction.ofPerm D.target
  let xs := Lifts.graphList D.project D.base.gens
  have hρ : Function.Injective ρ.toPerm := by
    rw [show ρ = _ from rfl,RightAction.toPerm_ofPerm]
    exact D.base.injective
  have hσ : Function.Injective σ.toPerm := by
    rw [show σ = _ from rfl,RightAction.toPerm_ofPerm]
    exact D.faithful
  have base := Paired.base ρ σ (List.finRange s) (List.finRange b)
    List.mem_finRange List.mem_finRange hρ hσ (listGroup xs)
  have h : recovered D y ∈ listGroup xs := Sift.recover_mem _ _ _ base (1,y)
  have he : listGroup xs = (listGroup D.base.gens).map ((MonoidHom.id H).prod D.project) :=
    listGroup_map _ _
  rw [he] at h
  obtain ⟨x,_,hx⟩ := h
  rw [← hx]
  rfl

theorem lift_eq (y : P) :
    visible D (D.lift y) = lift (D.base.gens.map (visible D)) (D.target y) := by
  have e := (graph_transport D).recover (initial s b) (rest s b)
    (Lifts.graphList D.project D.base.gens) (1,y)
  have h : graph D (1,y) = (1,D.target y) := Prod.ext (map_one D.base.action) rfl
  rw [graph_eq,h] at e
  simp only [Equiv.coe_refl,List.map_id] at e
  exact (show visible D (recovered D y).1 = graph D (recovered D y) from
    Prod.ext rfl (congrArg D.target (recovered_pair D y))).trans e

theorem full_eq (ys : List P) :
    (D.full ys).map (visible D) =
      full (D.base.gens.map (visible D)) (ys.map D.target) := by
  simp only [Projection.full,full,List.map_append,List.map_map,Function.comp_def,
    lift_eq,kernel_eq]

theorem generators_eq (ys : List P) :
    (D.generators ys).map (visible D) =
      generators (D.base.gens.map (visible D)) (ys.map D.target) := by
  rw [generators,← full_eq]
  exact (Window.compress_map (visible D) (visible_injective D) (Fibers.member_spec D.base)
    groupMember_spec (D.full ys)).symm

end GI.RAM.First.Factor
