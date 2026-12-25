module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionShardPairs

@[expose] public section

/-! # Select the first admissible transposition, including an empty complement -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Vector.Source GI.RAM.First.Affine.Chart
open scoped _root_.Classical

namespace Support
variable {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))
    (hn : Num Γ n) (seen : Visible Γ B)

theorem pairLength (h : Num Γ n) : Num Γ (fun i => (scanPairs (n i)).length) := by
  apply (h.mul h).congr
  intro i
  change n i * n i = (List.finRange (n i) ×ˢ List.finRange (n i)).length
  rw [List.length_product,List.length_finRange]

include hn seen in
theorem hitFlip (w : ∀ i, Fin (n i) × Fin (n i))
    (hw : ∀ i, (scanPairs (n i)).find? (admissible (B i)) = some (w i)) :
    Scan.Table Γ (fun i => Atoms.flip (B i) (List.finRange (n i))) := by
  obtain ⟨k,hk,t⟩ := find_some (l := fun i => scanPairs (n i)) (q := fun i => admissible (B i))
    (pairLength hn) (pairBits B hn seen) (g := w) hw
  have v := parts w ⟨k,hk,t⟩ hn
  apply Word.congr (Affine.ShortDomain.swap (fun i => (w i).1) (fun i => (w i).2) hn v.1 v.2)
  intro i
  have t : Atoms.pair (B i) (List.finRange (n i)) = some (w i) := hw i
  simp only [Atoms.flip,t]

include hn seen in
theorem flipTable :
    Scan.Table Γ (fun i => Atoms.flip (B i) (List.finRange (n i))) := by
  let l := fun i => scanPairs (n i)
  let q := fun i => admissible (B i)
  have len := pairLength hn
  have d := pairBits B hn seen
  let P := fun i => (l i).find? (q i) = none
  apply cases_word (P := P) (find_none (l := l) (q := q) len d)
  · let e := @Subtype.val α P
    apply Word.congr (Scan.Table.identity (hn.reindex e))
    intro i
    have t : Atoms.pair (B (e i)) (List.finRange (n (e i))) = none := i.property
    simp only [Atoms.flip,t,e]
    rfl
  let e := @Subtype.val α (fun i => ¬P i)
  have a : Visible (Γ.reindex e) (fun z => B (e z)) := by
    intro β Δ f hf
    exact seen (e := e ∘ f) ⟨hf.port,fun j z => hf.value j z⟩
  choose w hw using fun i : Subtype (fun i => ¬P i) => Option.ne_none_iff_exists'.mp i.property
  exact hitFlip _ (hn.reindex e) a w hw

end Support

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
