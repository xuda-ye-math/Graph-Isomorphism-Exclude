module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixActive

@[expose] public section

/-! # The product solver needs static address data and one uniform active-cell program -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

variable {G K I : α → Type} [∀ i, Group (G i)] [∀ i, Group (K i)]
    {n : α → ℕ} {U : ∀ i, (G i × K i) →* Perm (n i)}
    {F : ∀ i, ∀ p : Pair (G i × K i), p.Reply}
    {A : ∀ i, Named (G i) (I i)}
    [∀ i, DecidableEq (A i).Frame] [∀ i, DecidableEq (G i)]
    (D : ∀ i, Prefix.Data (A i) (K i)) (N : α → ℕ)
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

structure Ready (Γ : Formula.Context α)
    (U : ∀ i, (G i × K i) →* Perm (n i)) : Prop where
  depth : Num Γ N
  first : Archive.Visible Γ (fun i => initial (A i) (D i) (U i)) (Addresses D N)
  heights : Heights D N Γ
  emptyFrame : ∀ i, ([],[]) ∈ (D i).frames
  count : Num Γ (fun i => (roots D i).length)
  tests : RootTests D N Γ

def Cells (Γ : Formula.Context α) (U : ∀ i, (G i × K i) →* Perm (n i))
    (F : ∀ i, ∀ p : Pair (G i × K i), p.Reply) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ d : β → ℕ, Num Δ d → (∀ i, d i ≤ N (e i)) →
    Table (fun i => D (e i)) (N ∘ e) Δ (fun i => U (e i))
      (fun i => previous (A (e i)) (D (e i)) (N (e i)) (F (e i)) (d i)) →
    Active (fun i => D (e i)) (N ∘ e) (fun i => U (e i)) (fun i => F (e i)) d Δ

set_option maxHeartbeats 650000 in
theorem solver (h : Service Γ U F) (init : Ready D N Γ U) (act : Cells D N Γ U F) :
    Word Γ (fun i => Solvable.reply (U i) ((Prefix.solve (A i) (D i) (N i)).run (F i))) := by
  refine solve D N h ?_ init.emptyFrame init.count init.tests
  apply build D N h init.depth init.first
  intro β Δ e inc d hd le old
  refine layer (fun i => D (e i)) (N ∘ e) d (init.depth.weaken inc) hd (init.first.count.weaken inc)
    ?_ (act inc d hd le old)
  let m := fun i => (Addresses D N i).length
  let l := m ∘ e
  let f := fun z : Σ i, Fin (l i) => (⟨e z.1,z.2⟩ : Σ i, Fin (m i))
  have v : Inclusion (Γ.bindFin m) (Δ.bindFin l) f := by
    refine ⟨Option.map inc.port,?_⟩
    rintro (_ | key) z
    · rfl
    · exact inc.value key z.1
  have u := init.heights
  unfold Heights at u ⊢
  exact u.weaken v

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
