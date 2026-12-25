module

public import Isomorphism.LogSquared.FrameRAM.ReadingScan

@[expose] public section

/-! # Keep every representative with the prescribed defined arrow -/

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
    (hn : Num Γ n) (hv : PermList Γ (fun i => (xs i).map (v i)))


theorem through_live {U V : Type} [DecidableEq V] (g : U → Option V)
    (x : U) (hx : (g x).isSome) (l : List U) :
    (live g l).filter (fun y => decide (g y = g x)) =
      l.filter (fun y => decide (g y = g x)) := by
  rw [live, List.filter_filter]
  congr 1
  funext y
  by_cases e : g y = g x
  · simp [e, hx]
  · simp [e]

include hn hv in
theorem matching (hit : Hits (Γ := Γ) (f := f) (v := v))
    (same : Comparable (Γ := Γ) (f := f) (v := v))
    (g : ∀ i, X i) (hg : Scan.Table Γ (fun i => v i (g i)))
    (ok : ∀ i, (f i (g i)).isSome) :
    PermList Γ (fun i => ((xs i).filter (fun y => decide (f i y = f i (g i)))).map (v i)) := by
  let m := fun i => (xs i).length
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := hit inc (fun z => (xs z.1).get z.2) (Atom.Probe.entries (l := xs) (f := v) hv hn)
  have h := liveList f xs v hn hv t
  let a := fun i => live (f i) (xs i)
  let r := fun i => (a i).length
  have e : Inclusion Γ (Γ.bindFin r) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have w := Atom.Probe.entries (l := a) (f := v) h hn
  have q := same e (fun z => (a z.1).get z.2) (fun z => g z.1)
    w (hg.liftFin r) (fun z => ((live_iff _ _ _).mp (List.get_mem _ z.2)).2) (fun z => ok z.1)
  have k := Atom.Probe.singleIf
    (p := fun z => f z.1 ((a z.1).get z.2) = f z.1 (g z.1)) w q
  apply Word.congr (Atom.Probe.collect (l := a)
    (fun i x => if f i x = f i (g i) then [v i x] else [])
    (Atom.Probe.count (l := a) (f := v) h) k)
  intro i
  apply congrArg (Codec.permutation (n i)).list.put
  dsimp only
  rw [← through_live _ _ (ok i)]
  simpa only [decide_eq_true_eq] using
    (Atom.Probe.filter_eq (v i) (a i) (fun x => decide (f i x = f i (g i)))).symm

end Readings

end GI.LogSquared.FrameRAM
end
