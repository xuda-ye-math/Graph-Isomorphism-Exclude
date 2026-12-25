module

public import Isomorphism.LogSquared.FrameRAM.StrataMarkSize
public import Isomorphism.LogSquared.FrameRAM.SubtableList

@[expose] public section

/-! # Identity addresses for all the retained passive positions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
variable {α : Type} {Γ : Formula.Context α}
    {J : α → Type} {U : ∀ i, J i → Type} [∀ i j, Group (U i j)]
    {d : ∀ i, RegularOrder (U i) Unit}

section
variable {K : Type} {B : K → Type} [∀ j, Group (B j)] (a : RegularOrder B Unit)

def keyAt (j : K) := join (ones (a.labels j).rows.length) (ones (Roster.rank (a.labels j) 1))

def keys := store a.sites (keyAt a)

theorem sizeKeys {N : ℕ} (h : 2 ≤ N) (n : a.sites.rows.length ≤ N)
    (b : ∀ j, (a.labels j).rows.length ≤ N) : (keys a).length ≤ N^8 := by
  have narrow {x : ℕ} (e : x ≤ N) : (ones x).length ≤ N^1 := by simpa
  exact Tape.length _ _ h (by simpa using n : a.sites.rows.length ≤ N^1) fun j =>
    Size.joined h (narrow (b j)) (narrow ((Roster.position _ 1).isLt.le.trans (b j)))

omit [∀ j, Group (B j)] in
theorem singleton : a.tail.rows.length = 1 := by
  exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr
    (RegularOrder.number a.tail).symm).trans (by decide))
end

structure Directory (Γ : Formula.Context α) {J : α → Type} {U : ∀ i, J i → Type}
    [∀ i j, Group (U i j)] (d : ∀ i, RegularOrder (U i) Unit) : Prop where
  read : RegularOrder.Read Γ d
  one : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (d (e i)).sites.rows.length, Num Δ (fun i => (j i).val) →
    Num Δ (fun i => Roster.rank ((d (e i)).labels ((d (e i)).sites.rows.get (j i))) 1)

theorem writeKeys (h : Directory Γ d) : Word Γ (fun i => keys (d i)) := by
  let n := fun i => (d i).sites.rows.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply tabulate (fun i => (d i).sites) (fun i => keyAt (d i)) h.read.count
  exact join_word (h.read.size inc Sigma.snd (Num.finIndex Γ n)).ones
    (h.one inc Sigma.snd (Num.finIndex Γ n)).ones

theorem readKeys (h : Word Γ (fun i => keys (d i))) : Directory Γ d := by
  have r {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
      (j : ∀ i, Fin (d (e i)).sites.rows.length) (hj : Num Δ (fun i => (j i).val)) :=
    series_get (f := fun i k => keyAt (d (e i)) ((d (e i)).sites.rows.get k))
      (h.weaken inc) j hj
  refine ⟨⟨series_count (f := fun i k => keyAt (d i) ((d i).sites.rows.get k)) h,
    (Num.const Γ 1).congr (fun i => (singleton (d i)).symm),?_⟩,?_⟩
  · intro β Δ e inc j hj
    have w := r inc j hj
    unfold keyAt at w
    exact (read_join w).1
  intro β Δ e inc j hj
  have w := r inc j hj
  unfold keyAt at w
  exact (read_join w).2

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
