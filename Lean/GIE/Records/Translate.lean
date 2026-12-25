module

public import GIE.Records.Coset

@[expose] public section

/-! # Computing the translated target on the original list of weighted rows -/

noncomputable section
namespace GIE.Records

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv

open Weighted GI.RAM.First.Quartic.Inflation GIE.Machine

theorem translate {α : Type} {Γ : Context α} {u : α → ℕ} {g : ∀ i, Perm (Fin (u i))}
    {X : ∀ i, List (Row (u i))} (hu : Num Γ u) (hg : Scan.Table Γ g) (h : Given Γ X) :
    Given Γ (fun i => (X i).map (Weighted.map (push (g i)))) := by
  let n i := (X i).length
  have r := entry h
  exact h.map (B := fun i => Row (u i)) (g := fun _ => word roster)
    (fun i => Weighted.map (push (g i)))
    (writePair (push_word (hu.liftFin n) (hg.liftFin n) r.name) (writePair r.tag r.weight))

namespace Rows.Coset

def output (b : Coset) (S : CoprimeSolver) :=
  Solvable.reply (MonoidHom.id _) (b.solve S).answer

theorem normalize_word : Transform input (fun b => b.normalized.input) := by
  intro α Γ f w
  obtain ⟨a,r⟩ := readPair w
  have q := visible (x := fun i => (f i).q) a
  exact Visible.write (x := fun i => (f i).normalized)
    ⟨q.group,q.size,q.positions,q.left,translate q.size (g := fun i => (f i).pos) (readPair r).2 q.right⟩

theorem routine {k : ℕ} {S : CoprimeSolver}
    (h : Routine (k+1) Rows.t Rows.input (fun q => q.output S)) :
    Routine k (fun b => b.q.t) input (fun b => b.output S) := by
  refine restore (ι := Coset) (x := input) (y := fun b => b.normalized.input) (k := k) (t := fun b => b.q.t)
    (G := fun b => b.q.G) (v := fun b => b.q.v) (fun b => b.q.D.embedding)
    z (fun b => (b.normalized.solve S).answer) (h.pull normalized) normalize_word ?_ ?_
  · intro α Γ f w
    exact (visible (x := fun i => (f i).q) (readPair w).1).group.degree
  · intro α Γ f w
    exact (readPair (readPair w).2).1

end Rows.Coset

end GIE.Records
