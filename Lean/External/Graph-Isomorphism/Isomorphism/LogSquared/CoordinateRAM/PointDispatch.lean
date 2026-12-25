module

public import Isomorphism.LogSquared.CoordinateRAM.PointSignedProduct

@[expose] public section

/-! # Dispatch local products on the compression test of the underlying slot -/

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
open GI.RAM.Quartic
variable {m : α → ℕ}

abbrev shard (v : Branch) := v.z.R.Light
abbrev plain (v : Branch) := Native.Whole v.z.C v.z.c v.z.main v.z.O

def TestAt (Γ : Formula.Context α) (b : α → Branch)
    (u : ∀ i, (b i).z.N.G →* Perm (m i)) (x : ∀ i, (b i).Block) :=
  Spectral.At Γ (fun i => (b i).z.slots) (fun i => (b i).origin (x i)) →
  ∀ t : ∀ i, (b i).fixing (x i), Scan.Table Γ (fun i => u i (t i).val.val.val) →
  ∀ k l : ∀ i, Fin ((b i).rowsAt (x i)).length,
    Num Γ (fun i => (k i).val) → Num Γ (fun i => (l i).val) →
    Num Γ (fun i => bit ((b i).fixedTest (x i) (t i) (k i) (l i)))

theorem compressed (v : Branch) (x : v.Block) (h : compress v.z.C (v.origin x)) :
    ∃ a : v.shard, x = Sum.inl a := by
  cases x with
  | inl z => exact ⟨z,rfl⟩
  | inr z => exact (z.property.1 h).elim

theorem uncompressed (v : Branch) (x : v.Block) (h : ¬compress v.z.C (v.origin x)) :
    ∃ a : v.plain, x = Sum.inr a := by
  cases x with
  | inl z => exact (h z.property).elim
  | inr z => exact ⟨z,rfl⟩

theorem dispatch (u : ∀ i, (b i).z.N.G →* Perm (m i))
    (flag : ∀ x : ∀ i, (b i).Block, Spectral.At Γ (fun i => (b i).z.slots)
      (fun i => (b i).origin (x i)) →
      Num Γ (fun i => bit (compress (b i).z.C ((b i).origin (x i)))))
    (left : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ z : ∀ i, (b (e i)).shard,
      TestAt Δ (fun i => b (e i)) (fun i => u (e i)) (fun i => .inl (z i)))
    (right : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ z : ∀ i, (b (e i)).plain,
      TestAt Δ (fun i => b (e i)) (fun i => u (e i)) (fun i => .inr (z i))) :
    Stationary Γ b u := by
  intro x hx t ht k l hk hl
  let P := fun i => compress (b i).z.C ((b i).origin (x i))
  apply cases_word (P := P) (flag x hx)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have f : TestAt (Γ.reindex e) (fun i => b (e i)) (fun i => u (e i)) (fun i => x (e i)) := by
      choose z eq using fun i : Subtype P => (b (e i)).compressed (x (e i)) i.property
      rw [funext eq]
      exact left inc z
    have ht' : Scan.Table (Γ.reindex e) (fun i => u (e i) (t (e i)).val.val.val) :=
      Word.weaken ht inc
    unfold TestAt at f
    with_reducible_and_instances
      have q := f (hx.weaken inc) (fun i => t (e i)) ht'
        (fun i => k (e i)) (fun i => l (e i)) (hk.weaken inc) (hl.weaken inc)
      unfold Formula.Num at q
      exact q
  · let e := @Subtype.val α (fun i => ¬P i)
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have f : TestAt (Γ.reindex e) (fun i => b (e i)) (fun i => u (e i)) (fun i => x (e i)) := by
      choose z eq using fun i : Subtype (fun i => ¬P i) =>
        (b (e i)).uncompressed (x (e i)) i.property
      rw [funext eq]
      exact right inc z
    have ht' : Scan.Table (Γ.reindex e) (fun i => u (e i) (t (e i)).val.val.val) :=
      Word.weaken ht inc
    unfold TestAt at f
    with_reducible_and_instances
      have q := f (hx.weaken inc) (fun i => t (e i)) ht'
        (fun i => k (e i)) (fun i => l (e i)) (hk.weaken inc) (hl.weaken inc)
      unfold Formula.Num at q
      exact q

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
