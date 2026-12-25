module

public import GIReduce.LogSquared.Positions.TreeDualBridgeLayer
public import GITheory.Group.Maps

@[expose] public section

/-! # Generating a common product by one section and the right kernel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Function Subgroup
open scoped _root_.Classical
variable {G H X : Type} [Group G] [Group H] [Group X]
    (f : G →* H) (η : X →* H) (s : List G) (v : G → X) (l : List X)

def bridgeRows := s.map (fun g => (g,v g)) ++ productGenerators ([] : List G) l

theorem bridgeRows_eq (hs : listGroup s = ⊤) (hv : ∀ g, f g = η (v g))
    (hl : listGroup l = η.ker) :
    listGroup (bridgeRows s v l) = bridge f η := by
  rw [bridgeRows,listGroup_append,listGroup_product,hl,
    show listGroup ([] : List G) = ⊥ by simp [listGroup]]
  have hp : ∀ z ∈ s.map (fun g => (g,v g)), f z.1 = η z.2 := by
    intro z hz
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
    exact hv g
  have ht : listGroup ((s.map (fun g => (g,v g))).map Prod.fst) = ⊤ := by
    rw [List.map_map]
    change listGroup (s.map id) = ⊤
    rw [List.map_id,hs]
  exact (equalPairs_generated f η _ _ bot_le hp ht).trans (Subgroup.ext fun _ => Iff.rfl)

end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
