module

public import GIMachine.First.Affine.Chart.Points

@[expose] public section

/-!
# Computable markings at a single orbit

A marking gives the two dimensions, parent numbers and active mask.
The last field evaluates its point permutation on a supplied ambient
element. The same interface works for numbered and natural factors.
-/

namespace GI.RAM.First.Affine.Single

open Formula GI.Tables GI.Tables.Fixed

structure Marked {α : Type} (Γ : Context α) {G : α → Type} [∀ i, Group (G i)]
    (M : ∀ i, Label.Marking (G i)) (g : ∀ i, G i) : Prop where
  n : Num Γ (fun i => (M i).n)
  m : Num Γ (fun i => (M i).m)
  parent : Num (Γ.bindFin fun i => (M i).n) (fun j => ((M j.1).layer.parent j.2).val)
  active : Num (Γ.bindFin fun i => (M i).n) (fun j => Image.bit (j.2 ∈ (M j.1).active))
  move : Num (Γ.bindFin fun i => (M i).n)
    (fun j => ((M j.1).points.toPerm (g j.1) j.2).val)

structure NumberComputer : Prop where
  run : ∀ {α : Type} {Γ : Context α} (z : α → Chart.Job), Chart.Seeded Γ z →
    ∀ {a : ℕ} (hs : ∀ i, (z i).Small a), Num Γ (fun i => (z i).w.order) →
    ∀ {n : α → ℕ} (τ : ∀ i, RightAction (z i).x.P (Fin (n i)))
      (hb : ∀ i, (z i).B.group ≤ (τ i).toPerm.ker) (p : ∀ i, Fin (n i))
      (g : ∀ i, (z i).x.P), Scan.Table Γ (fun i => (g i).val) →
    Marked Γ (fun i => (((z i).smallColumn (hs i)).correct
      (τ i) (hb i) (p i) (z i).hd).toMarking) g

structure LetterComputer {a : ℕ} (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a) : Prop where
  run : ∀ {α : Type} {Γ : Context α} (z : α → Chart.Job), Chart.Seeded Γ z →
    ∀ (hs : ∀ i, ¬ (z i).Small a) {n : α → ℕ} (τ : ∀ i, RightAction (z i).x.P (Fin (n i)))
      (hb : ∀ i, (z i).B.group ≤ (τ i).toPerm.ker) (p : ∀ i, Fin (n i)), Num Γ n →
    Num Γ (fun i => (p i).val) →
    Image.PermList Γ (fun i => (z i).x.gens.map (τ i).toPerm) →
    ∀ (g : ∀ i, (z i).x.P), Scan.Table Γ (fun i => (g i).val) →
    Marked Γ (fun i => (((z i).largeColumn aut (hs i)).correct
      (τ i) (hb i) (p i) (z i).hd).toMarking) g

end GI.RAM.First.Affine.Single
