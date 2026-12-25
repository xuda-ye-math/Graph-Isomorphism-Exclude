module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Saturation
public import GIMachine.First.Quartic.LabelScheme.Schreier

@[expose] public section

/-!
# One stabilizer with an unencoded limit and an explicit upper bound
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.FiniteAlgebra.Transport GI.Tables GI.Service

open GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {v : α → Atom.View} {Y : α → Type} [∀ i, DecidableEq (Y i)]
    {ρ : ∀ i, RightAction (v i).G (Y i)} {x : ∀ i, Y i}

structure One (Γ : Context α) (v : α → Atom.View) {Y : α → Type}
    (ρ : ∀ i, RightAction (v i).G (Y i)) (x : ∀ i, Y i) : Prop where
  degree : Num Γ (fun i => (v i).n)
  compare : Seed.Matches Γ ρ x (fun i => (v i).act)

namespace One

variable (h : One Γ v ρ x)
include h

omit [∀ i, DecidableEq (Y i)] in
theorem pull {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (r j) i = Γ.val j (e i)) :
    One Δ (fun i => v (e i)) (Y := fun i => Y (e i))
      (fun i => ρ (e i)) (fun i => x (e i)) := by
  refine ⟨h.degree.pull e r he,?_⟩
  intro γ Θ f t hf g w hg hw
  exact h.compare Θ (fun j => e (f j)) (fun k => t (r k))
    (fun k j => (hf (r k) j).trans (he k (f j))) g w hg hw

variable (s : ∀ i, List (v i).G) (hs : PermList Γ (fun i => (s i).map (v i).act))
    {k b : α → ℕ} (hb : Num Γ b) (cap : ∀ i, k i ≤ b i)
    (small : ∀ i, Small (ρ i) (k i) (listGroup (s i)) (x i))

include hs hb cap small

theorem schreier : PermList Γ (fun i =>
    (Sift.schreierList (ρ i) (x i) (s i) (Sift.stages (ρ i) (x i) (s i) (b i))).map
      (v i).act) := by
  let l := fun i => Sift.stages (ρ i) (x i) (s i) (b i)
  have hl := Seed.stages ρ x (fun i => (v i).act) s h.degree hb hs
    (fun i => (length_le _ _ _ (small i) (b i)).trans (cap i)) h.compare
  exact First.Quartic.LabelScheme.Schreier.list (ρ := ρ) (x := x) (f := fun i => (v i).act)
    h.compare h.degree l hl s hs

theorem step : PermList Γ (fun i => ((v i).D.reduce
    ((Bounded.stabilize (ρ i) (x i) (s i) (k i)).getD [])).map (v i).act) := by
  apply Atom.Probe.short v _ h.degree
  apply Word.congr (h.schreier s hs hb cap small)
  intro i
  simp only [stabilize (ρ i) (x i) (s i) (small i) (cap i)]

end One

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
