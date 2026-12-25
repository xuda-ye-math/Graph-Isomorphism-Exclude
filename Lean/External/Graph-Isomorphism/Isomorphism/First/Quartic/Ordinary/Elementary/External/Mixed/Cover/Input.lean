module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Action
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Inputs for the ordered local seed scan
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

open GI.Position.Batches Local
open GI.RAM.First.Affine.Chart

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

structure Feed (Γ : Context α) (a : α → Task) : Prop where
  count : Num Γ (fun i => (board (a i)).n)
  width : Num Γ (fun i => (a i).width)
  power : Num Γ (fun i => 2^(board (a i)).n)
  parameter : Num Γ (fun i => (a i).S.t)
  actual : PermList Γ (fun i => (a i).N.R.actual.map (a i).act)
  good : ∀ i, (a i).Good

def Guided (Γ : Context α) (a : α → Task) :=
  (∀ i, (a i).S.policy = none) ∨
  ((∀ i, (a i).S.policy ≠ none) ∧
    Shown Γ (board ∘ a) (fun i => Policy.seed (a i).S.policy (a i).N))

theorem Guided.pull (g : Guided Γ a) (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Guided Δ (a ∘ e) := by
  rcases g with h|⟨h,v⟩
  · exact Or.inl fun i => h (e i)
  exact Or.inr ⟨fun i => h (e i),v.pull e k he⟩

structure Input (Γ : Context α) (a : α → Task) : Prop extends Feed Γ a where
  guided : Guided Γ a

namespace Input

variable (h : Input Γ a)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Input Δ (a ∘ e) where
  count := h.count.pull e k he
  width := h.width.pull e k he
  power := h.power.pull e k he
  parameter := h.parameter.pull e k he
  actual := h.actual.pull e k he
  good := fun i => h.good (e i)
  guided := h.guided.pull e k he

theorem liftFin (n : α → ℕ) : Input (Γ.bindFin n) (a ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem candidates : Roster Γ (board ∘ a) (fun i => (a i).N.candidates) :=
  choices (A := board ∘ a) h.count h.power (Cap.fixed_power h.parameter 2)

theorem budget : Num Γ (fun i => (a i).N.budget) :=
  (Cap.capped (Archive.Visible.count h.candidates)
    ((Num.const Γ 8).mul (Cap.fixed_power h.parameter 2))).congr fun _ => min_comm _ _

theorem supports : Roster Γ (board ∘ a) (fun i => (a i).N.supports) := by
  let m := fun i => (Subset.choices (a i).N.R.positions (a i).S.t).length
  have l := choices (A := board ∘ a) h.count h.power h.parameter
  have c := Shown.card (Γ := Γ.bindFin m) (A := fun z => board (a z.1))
    (I := fun z => (Subset.choices (a z.1).N.R.positions (a z.1).S.t).get z.2)
    (Archive.Visible.entries l)
  apply Archive.Visible.filter l (fun _ I => decide (0 < I.card))
  exact ((Num.const _ 0).iteLt c (Num.const _ 1) (Num.const _ 0)).congr
    fun _ => by simp only [decide_eq_true_eq,bit]; rfl

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

