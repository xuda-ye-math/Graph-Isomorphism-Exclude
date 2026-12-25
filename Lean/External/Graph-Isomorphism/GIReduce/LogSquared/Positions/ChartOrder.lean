module

public import GIReduce.LogSquared.Positions.ChartBudget
public import GIReduce.LogSquared.Positions.MixedCount

@[expose] public section

/-!
# Read positions and their lifted points in the order supplied by the atlas
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

def suborder (P : X → Prop) [DecidablePred P] : List (Subtype P) :=
  (D.positionOrder.positions.filter fun x => decide (P x)).attachWith P
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2

theorem suborder_full (P : X → Prop) [DecidablePred P] (x : Subtype P) :
    x ∈ suborder D P := by
  rw [suborder,List.mem_attachWith,List.mem_filter]
  exact ⟨D.positionOrder.complete _,decide_eq_true x.property⟩

theorem suborder_distinct (P : X → Prop) [DecidablePred P] :
    (suborder D P).Nodup :=
  List.nodup_attachWith.mpr (D.positionOrder.distinct.filter _)

theorem suborder_length (P : X → Prop) [DecidablePred P] :
    (suborder D P).length = Fintype.card (Subtype P) := by
  classical
  have he : (suborder D P).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (suborder_full D P x)
  rw [← List.toFinset_card_of_nodup (suborder_distinct D P),he,Finset.card_univ]

abbrev lightOrder : List (Light A w u) :=
  suborder D (fun x => w (A.color x) < Nat.clog 2 (u+2))

abbrev heavyOrder : List (Heavy A w u) :=
  suborder D (fun x => Nat.clog 2 (u+2) ≤ w (A.color x))

def lockOrder : List (Option (Heavy A w u)) := none :: (heavyOrder D).map some

theorem lock_full (i : Option (Heavy A w u)) : i ∈ lockOrder D := by
  cases i with
  | none => exact List.mem_cons_self
  | some x => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (suborder_full D _ x))

theorem lock_length : (lockOrder D).length = Fintype.card (Heavy A w u) + 1 := by
  rw [lockOrder,List.length_cons,List.length_map,heavyOrder,suborder_length]

variable [DecidableEq X]

abbrev orderedPoints := D.lifted.points D.positionOrder.positions
  (fun x => D.atColor (A.color x))

theorem ordered_full (p : D.lifted.Point) : p ∈ orderedPoints D :=
  (D.lifted.domain D.positionOrder.positions (fun x => D.atColor (A.color x))
    D.positionOrder.complete (fun _ => D.color_full _)).complete p

omit [DecidableEq X] in
theorem ordered_distinct : (orderedPoints D).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun z _ => ?_,D.positionOrder.distinct.imp ?_⟩
  · apply List.Nodup.map
    · intro b c h
      exact Subtype.ext (congrArg (fun t : D.lifted.Point => t.val.2) h)
    exact ((D.chart (A.color z)).elements.unique).map (D.encode _).injective
  · intro z t ne p hp hq
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨c,_,he⟩ := List.mem_map.mp hq
    exact ne (congrArg (fun v : D.lifted.Point => v.val.1) he.symm)

end Chart
end Mixed
end GI.LogSquared.Positions
end
