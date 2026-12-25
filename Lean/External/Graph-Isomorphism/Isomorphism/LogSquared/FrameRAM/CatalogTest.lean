module

public import Isomorphism.LogSquared.FrameRAM.CatalogPick

@[expose] public section

/-! # Test the selected Sylow normalizer in the current group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Subgroup

namespace LocalSylow
variable {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (faithful : ∀ i, Function.Injective (u i))
    (hn : Num Γ n)

open scoped _root_.Classical
variable (C : ∀ i, Catalog (G i)) (s : ∀ i, List (G i))
    (hc : PermList Γ (fun i => (C i).xs.map (u i)))
    (hs : PermList Γ (fun i => (s i).map (u i)))
variable {p : α → ℕ} (hp : Num Γ p) (pr : ∀ i, (p i).Prime)
include hn faithful hc hs hp pr

theorem recognize :
    RowScan.Test (fun i => (u i).comp (listGroup (s i)).subtype)
      (fun i => GI.Supplement.nested (C i).K (C i).choice (listGroup (s i)) (p i)) Γ := by
  let J := fun i => listGroup (s i)
  let f := fun i => (u i).comp (J i).subtype
  let a := fun i => (C i).input (J i) (p i) (u i) (faithful i) (pr i)
  have hx := intersection u faithful hn C s hc hs
  have size := Atom.Probe.count (l := fun i => (C i).rows (J i))
    (f := fun i => ⇑((u i).comp ((C i).embed (J i)))) hx
  have h : Readable Γ a := ⟨hn,size.congr (fun i =>
    ((C i).order (J i) (p i) (u i) (faithful i) (pr i)).symm),hp,hx⟩
  let l := fun i => ((C i).gens (J i) (p i)).map ((C i).K.subgroupOf (J i)).subtype
  have hl : PermList Γ (fun i => (l i).map (f i)) := by
    apply Word.congr h.pgens
    intro i
    simp only [l,List.map_map]
    rfl
  have eq : ∀ i, normalizer (listGroup (l i)) =
      GI.Supplement.nested (C i).K (C i).choice (J i) (p i) := by
    intro i
    unfold l
    rw [listGroup_map,(C i).exact_gens _ _ (pr i)]
    rfl
  have r : RowScan.Test f (fun i => normalizer (listGroup (l i))) Γ :=
    normalizes f (fun i => (faithful i).comp (J i).subtype_injective) hn l hl
  intro β Δ e inc g hg
  apply (r (e := e) inc g hg).congr
  intro i
  exact congrArg bit (congrArg (fun H : Subgroup (J (e i)) => g i ∈ H) (eq (e i)))

end LocalSylow

end GI.LogSquared.FrameRAM
end
