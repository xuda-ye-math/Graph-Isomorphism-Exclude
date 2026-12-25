module

public import Isomorphism.First.Quartic.Ordinary.RowBall.Stage

@[expose] public section

/-!
# Reading the moving control action on a stabilizer

For each row it suffices to know the local degree and the images
of its ordered stabilizer generators. Lifting through the faithful
cover then evaluates the control action on any given list mapping
into that stabilizer.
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
variable {C : ∀ b, (t b).MovingRows (a b)}

structure Control (Γ : Context α)
    (t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b))
    (C : ∀ b, (t b).MovingRows (a b)) : Prop where
  size : Num (Γ.bindFin k) (fun y => (C y.1).degree y.2)
  actions : PermList (Γ.bindFin k)
    (fun y => ((t y.1).subgroupGens y.2).map ((C y.1).action y.2))

namespace Control

variable (h : Control Γ t C)
include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j b, Δ.val (r j) b = Γ.val j (e b)) :
    Control Δ (fun b => t (e b)) (fun b => C (e b)) := by
  let D := Δ.bindFin (fun b => k (e b))
  let f := fun y : Σ b, Fin (k (e b)) => (⟨e y.1,y.2⟩ : Σ b, Fin (k b))
  have hv : ∀ j y, D.val (Option.map r j) y = (Γ.bindFin k).val j (f y) := by
    rintro (_ | j) y
    · rfl
    exact he _ _
  exact ⟨h.size.pull f (Option.map r) hv,Word.pull h.actions f (Option.map r) hv⟩

theorem degree (i : ∀ b, Fin (k b)) (hi : Num Γ (fun b => (i b).val)) :
    Num Γ (fun b => (C b).degree (i b)) := chooseNum h.size i hi

theorem list {H : α → Type} [∀ b, Group (H b)] (data : Data Γ t)
    (i : ∀ b, Fin (k b)) (hi : Num Γ (fun b => (i b).val))
    (v : ∀ b, H b →* (t b).S.isotropy (i b)) (l : ∀ b, List (H b))
    (hl : PermList Γ (fun b => (l b).map
      (((t b).cover.comp ((t b).S.isotropy (i b)).subtype).comp (v b)))) :
    PermList Γ (fun b => (l b).map (((C b).action (i b)).comp (v b))) := by
  let w := fun b => (t b).cover.comp ((t b).S.isotropy (i b)).subtype
  let y := fun b => (l b).map (v b)
  have src : PermList Γ (fun b => (y b).map (w b)) := by
    apply Word.congr hl
    intro b
    simp only [y,List.map_map]
    rfl
  have hv : PermList Γ (fun b => ((t b).subgroupGens (i b)).map ((C b).action (i b))) :=
    GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.select_word h.actions i hi
  have image := Atom.Lift.transfer w (fun b => (C b).action (i b))
    (fun b => (t b).faithful.comp ((t b).S.isotropy (i b)).subtype_injective)
    (fun b => (t b).subgroupGens (i b)) y (fun b => (t b).subgroupGens_eq (i b))
    data.degree (h.degree i hi) (data.subgroupGens i hi) hv src
  apply Word.congr image
  intro b
  simp only [y,List.map_map]
  rfl

end Control
end GI.RAM.Quartic.Focus

