module

public import Isomorphism.First.Quartic.Ordinary.RowBall.Sample
public import Isomorphism.First.Quartic.Ordinary.RowMarked.Split

@[expose] public section

/-!
# Visible data for a rooted round

The current list and its representative use the faithful cover action.
A projected column on the old top suffices to evaluate the action on
parts. The incidence bits of a part are the union of the fibers of the
rows owned by that part in the next ball.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open GI.Faithful.Ordinary

variable {α : Type} {Γ : Context α} {d m s k n a l : α → ℕ}
    {G Q : α → Type} [∀ b, Group (G b)] [∀ b, Group (Q b)]
    {t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b)}
    {A : ∀ b, Parts (t b).S.rows (Fin (l b))}
    {i : ∀ b, Fin (k b)} {u : α → ℕ} {c : ∀ b, Fin (n b) → Bool}
    {z : ∀ b, GeneratorCoset ((t b).S.isotropy (i b))}

structure Boundary (Γ : Context α)
    (t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b))
    (A : ∀ b, Parts (t b).S.rows (Fin (l b)))
    (i : ∀ b, Fin (k b)) (u : α → ℕ) (c : ∀ b, Fin (n b) → Bool)
    (z : ∀ b, GeneratorCoset ((t b).S.isotropy (i b))) : Prop where
  data : Data Γ t
  parts : Regions Γ A
  action : PermList Γ (fun b => (t b).numbered.gens.map (A b).action.toPerm)
  root : Num Γ (fun b => (i b).val)
  radius : Num Γ u
  target : Word Γ (fun b => List.ofFn (c b))
  gens : PermList Γ (fun b => (z b).generators.map
    ((t b).cover.comp ((t b).S.isotropy (i b)).subtype))
  rep : Scan.Table Γ (fun b => (t b).cover (z b).rep.val)

namespace Boundary

variable (h : Boundary Γ t A i u c z)
    (hp : ∀ b, GammaHat (d b) (t b).S.points.toPerm.range)
include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j b, Δ.val (r j) b = Γ.val j (e b)) :
    Boundary Δ (fun b => t (e b)) (fun b => A (e b)) (fun b => i (e b))
      (fun b => u (e b)) (fun b => c (e b)) (fun b => z (e b)) :=
  ⟨h.data.pull e r he,h.parts.pull e r he,Word.pull h.action e r he,h.root.pull e r he,
    h.radius.pull e r he,h.target.pull e r he,Word.pull h.gens e r he,Word.pull h.rep e r he⟩

theorem liftFin (v : α → ℕ) :
    Boundary (Γ.bindFin v) (fun y => t y.1) (fun y => A y.1) (fun y => i y.1)
      (fun y => u y.1) (fun y => c y.1) (fun y => z y.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem incident (p : ∀ b, Fin (l b)) (x : ∀ b, Fin (n b))
    (hr : Num Γ (fun b => (p b).val)) (hx : Num Γ (fun b => (x b).val)) :
    Num Γ (fun b => bit (((t b).stageProblem (A b) (i b) (u b) (c b) (z b) (hp b)).incidence
      (p b) (x b) = true)) := by
  let owned := fun b => Linked.Input.CompactRows.owned (A b) (i b) (u b) (p b)
  have hs := h.parts.owned i h.root h.radius p hr
  have hj := Num.finIndex Γ k
  have hy := (h.data.liftFin k).inFiber Sigma.snd hj (fun y => x y.1) (hx.liftFin k)
  apply (First.Quartic.LabelScheme.bit_exists
    (q := fun b j => j ∈ owned b ∧ x b ∈ (t b).S.fiber j)
    h.data.rowCount (bit_and ((Flags.liftFin hs k).item Sigma.snd hj) hy)).congr
  intro b
  rw [Linked.Input.incidence_eq]
  change _ = bit (∃ j ∈ (A b).ball (i b) (u b + 1),
    (A b).owner ((A b).ball (i b) (u b)) j = p b ∧ x b ∈ (t b).S.fiber j)
  simp only [owned,Linked.Input.CompactRows.owned,Finset.mem_filter,and_assoc]

theorem incidence :
    Word Γ (fun b => incidenceBits
      ((t b).stageProblem (A b) (i b) (u b) (c b) (z b) (hp b))) := by
  let v := fun y : Σ b, Fin (l b) => n y.1
  apply square (f := fun b =>
    ((t b).stageProblem (A b) (i b) (u b) (c b) (z b) (hp b)).incidence)
    h.parts.parts h.data.pointCount
  exact ((h.liftFin l).liftFin v).incident (fun y => hp y.1.1) (fun y => y.1.2) Sigma.snd
    ((Num.finIndex Γ l).liftFin v) (Num.finIndex (Γ.bindFin l) v)

end Boundary
end GI.RAM.Quartic.Focus

