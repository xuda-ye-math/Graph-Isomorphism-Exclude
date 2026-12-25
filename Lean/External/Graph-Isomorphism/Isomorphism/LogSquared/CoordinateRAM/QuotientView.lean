module

public import Isomorphism.LogSquared.CoordinateRAM.Recognize

@[expose] public section

/-! # Obtain faithful permutation columns of a simple quotient from its kernel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.Large.Linear.Engine.Order (binary_order)
open GI.Height.Compute GI.Vector.Affine.Search

variable (v : α → Atom.View) (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    {T : α → Type} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    (φ : ∀ i, (v i).G →* T i) (hφ : ∀ i, Function.Surjective (φ i))
    (t : ∀ i, List (v i).G) (ht : ∀ i, listGroup (t i) = (φ i).ker)
    (hn : Num Γ (fun i => (v i).n)) (hg : Shown Γ v s) (hu : Shown Γ v t)

include hs hφ ht hn hg hu
theorem presented :
    ∃ k : α → ℕ, ∃ f : ∀ i, T i →* Perm (k i), Num Γ k ∧ (∀ i, Function.Injective (f i)) ∧
      PermList Γ (fun i => ((s i).map (φ i)).map (f i)) := by
  let E := fun i => Enumerate.model (v i) (s i) (hs i) (φ i) (hφ i) (t i) (ht i)
  let V := fun i => Enumerate.view (E i)
  choose e he using fun i => (E i).simple
  let f := fun i => (V i).act.comp (e i).symm.toMonoidHom
  obtain ⟨k,w⟩ := Enumerate.forward v s hs φ hφ t ht hn hg hu
  refine ⟨fun i => (V i).n,f,k,fun i => (V i).faithful.comp (e i).symm.injective,?_⟩
  apply Word.congr w
  intro i
  apply congrArg (Codec.permutation (V i).n).list.put
  dsimp only
  erw [List.map_map]
  apply List.map_congr_left
  intro g _
  apply congrArg (V i).act
  exact ((e i).symm_apply_eq.mpr ((E i).forward_eq (t i) (v i).D (ht i) (e i) (he i) g).symm).symm

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
