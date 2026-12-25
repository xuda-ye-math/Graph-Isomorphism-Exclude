module

public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Cells
public import Isomorphism.SingleExponential.Auxiliary.Basis.Lists

@[expose] public section

/-!
# Executing the color comparison

Testing all pairs decides the full case before asking the table
solver. In the remaining case read the exact solution coset, with
the solver's original ordered answer.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.ColorRAM

open GI.Auxiliary.SingleExponential.Components GI.Auxiliary.SingleExponential.Components.Covering
open GI.Faithful

open Formula First First.Image First.Quartic.Inflation First.Quartic.LabelScheme BasisRAM

variable {α β : Type} {Γ : Context α} {Δ : Context β} {s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

structure Read (Γ : Context α) (π : ∀ i, G i →* Perm (s i))
    (D : ∀ i, Deck (G i)) (x y : ∀ i, (D i).Index → ℕ) : Prop where
  shown : CoverRAM.Display Γ π D
  colors : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (D (e i)).Index, Num Δ (fun i => (j i).val) →
      Num Δ (fun i => x (e i) (j i)) ∧ Num Δ (fun i => y (e i) (j i))

namespace Read

variable {π : ∀ i, G i →* Perm (s i)} {D : ∀ i, Deck (G i)}
    {x y : ∀ i, (D i).Index → ℕ} (h : Read Γ π D x y)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Read Δ (fun i => π (e i)) (fun i => D (e i))
      (fun i => x (e i)) (fun i => y (e i)) where
  shown := h.shown.weaken f
  colors u := h.colors (e := e ∘ _) ⟨u.port ∘ f.port,fun t i =>
    (u.value (f.port t) i).trans (f.value t _)⟩

theorem full : Num Γ (fun i => bit (((D i).colors (x i) (y i)).solutions = Set.univ)) := by
  let n := fun i => (D i).size
  let m := fun z : Σ i, Fin (n i) => n z.1
  have t := h.colors (e := Sigma.fst) (Δ := Γ.bindFin n)
    ⟨some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ n)
  have v := h.colors (e := Sigma.fst ∘ Sigma.fst) (Δ := (Γ.bindFin n).bindFin m)
    ⟨some ∘ some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex _ m)
  have r := allFin (P := fun z j => x z.1 z.2 = y z.1 j) (h.shown.size.liftFin n)
    (bit_eq_num (t.1.liftFin m) v.2)
  exact (allFin (P := fun i j => ∀ k, x i j = y i k) h.shown.size r).congr fun i =>
    congrArg bit (propext (full_iff _ _ _).symm)

variable [∀ i, DecidableEq (G i)] (l : ∀ i, List (G i)) (hl : ∀ i, listGroup (l i) = ⊤)
    (hg : PermList Γ (fun i => (l i).map (π i))) (hb : Num Γ (fun i => 2^s i))
include hg hb

theorem visible :
    SmallTable.Visible Γ (fun i => problem (π i) (h.shown.faithful i)
      (l i) (hl i) (D i) (x i) (y i)) where
  degree := h.shown.degree
  budget := hb
  rows := h.shown.size
  labels := hg
  action := h.shown.actionList l hg
  cells u j k hj hk := (h.shown.weaken u).cell j hj k hk
    (h.colors u j hj).1 (h.colors u k hk).2

theorem restriction (S : SmallTable.Solver)
    (e : ∀ i, ((D i).colors (x i) (y i)).solutions ≠ Set.univ) :
    Word Γ (fun i => Solvable.reply (π i) (restrict (π i) (h.shown.faithful i) (l i)
      (hl i) (D i) (x i) (y i) S (e i)).answer) :=
  S.physical (h.visible l hl hg hb)

end Read

end GI.RAM.Auxiliary.SingleExponential.Components.ColorRAM
