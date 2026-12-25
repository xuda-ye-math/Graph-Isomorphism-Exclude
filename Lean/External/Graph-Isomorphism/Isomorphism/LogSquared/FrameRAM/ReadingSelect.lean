module

public import Isomorphism.LogSquared.FrameRAM.ReadingLast

@[expose] public section

/-! # Retrieve one actual transporter per key in the prescribed order -/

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

theorem selection : PermList Γ (fun i => (selected (f i) (xs i)).map (v i)) := by
  let a := fun i => live (f i) (xs i)
  let b := fun i => keys (f i) (xs i)
  let r := fun i => (b i).length
  let m := fun z : Σ i, Fin (r i) => (a z.1).length
  let x := fun z : Σ i, Fin (r i) => (b z.1).get z.2
  have inc : Inclusion Γ ((Γ.bindFin r).bindFin m) (fun z => z.1.1) :=
    ⟨fun j => some (some j),fun _ _ => rfl⟩
  have h := keyList f xs v hn ha eq
  have c := Atom.Probe.count (l := b) (f := v) h
  have g := Atom.Probe.entries (l := b) (f := v) h hn
  have t := Atom.Probe.entries (l := fun z => a z.1) (f := fun z => v z.1)
    (ha.liftFin r) (hn.liftFin r)
  have e := eq inc (fun z => (a z.1.1).get z.2) (fun z => x z.1)
    t (g.liftFin m) (fun z => ((live_iff _ _ _).mp (List.get_mem _ z.2)).2)
    (fun z => ((live_iff _ _ _).mp (inLive _ _ _ (List.get_mem _ z.1.2))).2)
  obtain ⟨j,hj,he⟩ := find_some (l := fun z => a z.1) (q := fun z => sameKey (f z.1) (x z))
    ((Atom.Probe.count (l := a) (f := v) ha).liftFin r)
    (e.congr fun z => by simp only [sameKey,decide_eq_true_eq])
    (fun z => found (f z.1) (xs z.1) (x z) (List.get_mem _ z.2))
  have u := Atom.Probe.get (l := fun z => a z.1) (f := fun z => v z.1)
    (ha.liftFin r) (hn.liftFin r) (i := j) hj
  simp only [selected,List.map_map]
  apply Atom.Probe.mapTables (l := b) (fun i => v i ∘ pick (f i) (xs i)) c
  exact Word.congr u (fun z => congrArg (fun y => (Codec.permutation _).put (v z.1 y)) (he z))

end Readings

end GI.LogSquared.FrameRAM
end
