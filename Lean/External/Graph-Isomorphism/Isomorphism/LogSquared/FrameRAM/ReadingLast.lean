module

public import Isomorphism.LogSquared.FrameRAM.ReadingLive

@[expose] public section

/-! # The last occurrence order of distinct live arrows is computable -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Affine.Chart.Letters
open GI.LogSquared.Wide.Wire.CosetPlay
namespace Readings
variable {X Y : α → Type} [∀ i, DecidableEq (Y i)] {n : α → ℕ}
    (f : ∀ i, X i → Option (Y i)) (xs : ∀ i, List (X i)) (v : ∀ i, X i → Perm (n i))
    (hn : Num Γ n)
    (ha : PermList Γ (fun i => (live (f i) (xs i)).map (v i)))
    (eq : Comparable (Γ := Γ) (f := f) (v := v))
include hn ha eq

theorem keyList : PermList Γ (fun i => (keys (f i) (xs i)).map (v i)) := by
  let a := fun i => live (f i) (xs i)
  let r := fun i => (a i).length
  let m := fun z : Σ i, Fin (r i) => r z.1
  have inc : Inclusion Γ ((Γ.bindFin r).bindFin m) (fun z => z.1.1) :=
    ⟨fun j => some (some j),fun _ _ => rfl⟩
  have c := Atom.Probe.count (l := a) (f := v) ha
  have g := Atom.Probe.entries (l := a) (f := v) ha hn
  have t := Atom.Probe.entries (l := fun z => a z.1) (f := fun z => v z.1)
    (ha.liftFin r) (hn.liftFin r)
  have good : ∀ i, ∀ k : Fin (r i), (f i ((a i).get k)).isSome :=
    fun i k => ((live_iff _ _ _).mp (List.get_mem _ k)).2
  have e := eq inc (fun z => (a z.1.1).get z.1.2) (fun z => (a z.1.1).get z.2)
    (g.liftFin m) t (fun z => good _ _) (fun z => good _ _)
  exact keep_column (l := a) f v hn ha (lastRows a f c e)

end Readings

end GI.LogSquared.FrameRAM
end
