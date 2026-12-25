module

public import Isomorphism.LogSquared.CoordinateRAM.PointBlockLaw

@[expose] public section

/-! # Reduce cover products at any numbered site to the block orbit representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}

open PointBoard GI.RAM.Quartic

abbrev localLaw (v : Branch) (x : v.Block) : Law :=
  law (localChart v.z.R v.z.c v.z.main v.z.O x).elements.rows

abbrev lawAt (v : Branch) (r : v.z.Row) : Law :=
  law (v.atlas.chart (v.board.A.color r)).elements.rows

theorem blockLaw (v : Branch) (r : v.z.Row) (h : v.z.tag r = 0) :
    ∃ x : v.Block, v.z.origin r = v.origin x ∧
      v.lawAt r = v.localLaw (v.representative x) := by
  cases r with
  | inl x =>
    refine ⟨x,rfl,?_⟩
    dsimp only [lawAt,localLaw,representative,board,atlas]
    with_reducible_and_instances exact block_law v.z.R v.z.c v.z.main v.z.O v.D x
  | inr x => exact absurd h (Nat.succ_ne_zero _)

theorem letterLaw (v : Branch) (r : v.z.Row) (h : v.z.tag r ≠ 0) :
    v.lawAt r = fun _ _ _ => True := by
  cases r with
  | inl x => exact (h rfl).elim
  | inr x => exact law_one

def BlockLaws (Γ : Formula.Context α) (b : α → Branch) :=
  ∀ x : ∀ i, (b i).Block, Spectral.At Γ (fun i => (b i).z.slots)
    (fun i => (b i).origin (x i)) →
    ∀ j k m : α → ℕ, Num Γ j → Num Γ k → Num Γ m →
      Num Γ (fun i => bit ((b i).localLaw (x i) (j i) (k i) (m i)))

theorem coverLaws {m : α → ℕ} (u : ∀ i, (b i).z.N.G →* Perm (m i))
    (h : Selected Γ b) (n : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      Navigates Δ (fun i => b (e i)) (fun i => u (e i)))
    (l : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      BlockLaws Δ (fun i => b (e i))) : Laws Γ (fun i => (b i).board) := by
  intro s hs j k w hj hk hw
  let r := fun i => (b i).position (s i)
  have hr := h.read s hs
  let P := fun i => (b i).z.tag (r i) = 0
  change Num Γ (fun i => bit ((b i).lawAt (r i) (j i) (k i) (w i)))
  apply cases_word (P := P) (bit_isZero hr.tag)
  · let f := @Subtype.val α P
    choose x eq hl using fun i : Subtype P => (b (f i)).blockLaw (r (f i)) i.property
    have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    obtain ⟨z,hz,hv⟩ := hr.slot.weaken inc
    have nv := n inc x ⟨z,hz,fun i => (hv i).trans (eq i)⟩
    unfold BlockLaws at l
    with_reducible_and_instances
      have t := l (Δ := Γ.reindex f) (e := f) inc (fun i => (b (f i)).representative (x i)) nv.left
        _ _ _ (hj.weaken inc) (hk.weaken inc) (hw.weaken inc)
      unfold Formula.Num at t
      refine Word.congr t ?_
    intro i
    have q := congrArg (fun t : Law => ones (bit (t (j i.val) (k i.val) (w i.val)))) (hl i).symm
    with_reducible_and_instances exact q
  · apply Num.congr (Num.const _ (bit True))
    intro i
    exact congrArg (fun t : Law => bit (t (j i.val) (k i.val) (w i.val)))
      ((b i.val).letterLaw (r i.val) i.property).symm

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
