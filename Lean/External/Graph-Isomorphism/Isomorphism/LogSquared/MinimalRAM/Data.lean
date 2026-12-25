module

public import Isomorphism.LogSquared.MinimalRAM.Tables

@[expose] public section

/-! # Computing the safety test and the generator-image data -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



namespace Read

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {G T : α → Type} [∀ i, Group (G i)] [∀ i, Group (T i)]
    (d : ∀ i, Block (G i) (T i) (n i))
    (f : ∀ i, G i →* G i) (h : ∀ i, (d i).Stable (f i))

structure Params (Γ : Context α) : Prop where
  degree : Num Γ n
  gens : PermList Γ (fun i => (d i).s.map (d i).act)
  rels : PermList Γ (fun i => (d i).r.map (d i).act)
  proposed : PermList Γ (fun i => ((d i).s.map (f i)).map (d i).act)

variable (p : Params d f Γ)
include p

theorem given : Explicit.Wire.Given Γ (fun i => (d i).cover) := by
  refine ⟨p.degree,?_,?_⟩
  · exact Word.congr p.gens fun i =>
      congrArg (Codec.permutation (n i)).list.put (d i).tables.symm
  · exact Word.congr p.rels fun i =>
      congrArg (Codec.permutation (n i)).list.put (d i).relations.symm

theorem safe : Num Γ (fun i => bit ((d i).Safe (f i))) := by
  apply (p.proposed.included p.gens p.degree).congr
  intro i
  rw [listGroup_map,listGroup_map,listGroup_map,
    Subgroup.map_le_map_iff_of_injective (d i).faithful]
  rfl

theorem selected : PermList Γ (fun i => ((d i).s.map ((d i).use (f i))).map (d i).act) := by
  refine cases_word (safe d f p) ?_ ?_
  · apply Word.congr (p.proposed.reindex Subtype.val)
    intro i
    simp only [Block.use,ite_eq_left i.property]
  · apply Word.congr (p.gens.reindex Subtype.val)
    intro i
    simp only [Block.use,ite_eq_right i.property,MonoidHom.coe_id,
      List.map_id]

theorem arrow : Morphism.Data (fun i => (d i).arrow (f i) (h i)) Γ :=
  ⟨given d f p,given d f p,Word.congr (selected d f p)
    fun i => congrArg (Codec.permutation (n i)).list.put ((d i).images (f i) (h i)).symm⟩

theorem result :
    Scan.Table Γ (fun i => (d i).act ((d i).component (f i) (h i))) := by
  apply Word.congr (InnerRAM.output _ (arrow d f h p))
  exact fun i => congrArg (Codec.permutation (n i)).put ((d i).result (f i) (h i))

end Read

end GI.LogSquared.MinimalRAM
end
