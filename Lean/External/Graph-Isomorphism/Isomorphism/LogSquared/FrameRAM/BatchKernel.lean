module

public import Isomorphism.LogSquared.FrameRAM.SweepRows

@[expose] public section

/-! # List generators supported on a single displayed batch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

variable (v : Node) (l : List v.v.P.I) (ys : List v.Y) (B : Finset v.v.P.I)

abbrev topSeeds := asMembers (⊤ : Subgroup v.H) v.seeds v.seed_top

def supportedList :=
  (v.block ⊤ l (v.silentRows ⊤ ys v.topSeeds) B).map (⊤ : Subgroup v.H).subtype

theorem supported_eq (full : ∀ i, i ∈ l) (points : ∀ y, y ∈ ys) :
    listGroup (v.supportedList l ys B) = v.inside B := by
  rw [supportedList,listGroup_map,v.block_eq _ _ _ _ full
    (v.silent_eq _ _ _ points (asMembers_generated _ _ _))]
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h,t⟩ := (supported_iff _ _ _ _).mp hx
    exact (supported_iff _ _ _ _).mpr ⟨h,t⟩
  intro hg
  obtain ⟨h,t⟩ := (supported_iff _ _ _ _).mp hg
  exact ⟨⟨g,Subgroup.mem_top _⟩,(supported_iff _ _ _ _).mpr ⟨h,t⟩,rfl⟩

section
variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    (B : ∀ i, Finset (a i).v.P.I)

theorem Entry.supported (h : Entry Γ a l) (p : PointsRead Γ a ys) (hb : Mask Γ a l B) :
    PermList Γ (fun i => ((a i).supportedList (l i) (ys i) (B i)).map (a i).act) := by
  let J : ∀ i, Subgroup (a i).H := fun _ => ⊤
  have t : PermList Γ (fun i => (a i).topSeeds.map ((a i).repr (J i))) := by
    apply Word.congr h.seeds
    intro i
    simp only [topSeeds,asMembers,List.map_map]
    exact congrArg (Codec.permutation _).list.put
      (List.attach_map_val (l := (a i).seeds) (f := ⇑(a i).act)).symm
  have s := p.rows h.degree J (fun i => (a i).topSeeds) t
  apply Word.congr (h.blockList J _ B hb s)
  intro i
  simp only [supportedList,List.map_map]
  rfl

end

end Node

end GI.LogSquared.FrameRAM
end
