module

public import Isomorphism.First.Enumeration.Mixed.Selection.Lists

@[expose] public section

/-!
# A displayed position action and one weighted selection
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

structure World where
  B : Board
  G : Type
  [groupG : Group G]
  ρ : RightAction G B.X
  gens : List G
  generated : listGroup gens = ⊤
  d : ℕ
  hd : 5 ≤ d
  sizes : Sizes d G
  E : Finset B.X
  b : ℕ

attribute [instance] World.groupG

namespace World

variable (u : World)

abbrev perm : u.G →* Perm u.B.n :=
  u.B.rank.permCongrHom.toMonoidHom.comp u.ρ.toPerm

abbrev family := GI.Selection.build u.ρ u.gens u.generated u.B.d u.hd u.sizes

abbrev scan (v : Site u.ρ) := candidates u.E u.b v

abbrev output := u.family.choose u.E u.b

theorem moved (g : u.G) (i : Fin u.B.n) :
    u.B.slot ((u.perm g)⁻¹ i) = u.ρ.act (u.B.slot i) g := by
  rw [← map_inv]
  exact (u.B.rank.symm_apply_apply _).trans (congrArg (u.ρ.act _) (inv_inv g))

end World

variable {α β : Type} {Γ : Context α} {Δ : Context β} {u : α → World}

structure Input (Γ : Context α) (u : α → World) : Prop where
  masks : Num Γ (fun i => 2^(u i).B.n)
  columns : PermList Γ (fun i => (u i).gens.map (u i).perm)
  active : Shown Γ (fun i => (u i).B) (fun i => (u i).E)
  goal : Num Γ (fun i => (u i).b)

namespace Input

variable (h : Input Γ u)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Input Δ (u ∘ e) :=
  ⟨h.masks.pull e k he,h.columns.pull e k he,h.active.pull e k he,h.goal.pull e k he⟩

theorem reindex (e : β → α) : Input (Γ.reindex e) (u ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (n : α → ℕ) : Input (Γ.bindFin n) (u ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem degree : Num Γ (fun i => (u i).B.n) := Shown.size h.active

theorem generators : Num Γ (fun i => (u i).gens.length) :=
  h.columns.count.congr fun _ => List.length_map _

theorem subsets {n : α → ℕ} (hn : Num Γ n) (hs : ∀ i, n i ≤ (u i).B.n) :
    Num Γ (fun i => 2^n i) :=
  (Cap.capped h.masks hn).congr fun i => min_eq_right (Nat.pow_le_pow_right (by decide) (hs i))

end Input

structure Panel (Γ : Context α) {u : α → World} (v : ∀ i, Site (u i).ρ) : Prop where
  table : Sheet Γ (fun i => (u i).B) (fun i => (v i).children)
  bounded : ∀ i, (v i).arity ≤ (u i).B.n

namespace Panel

variable {v : ∀ i, Site (u i).ρ} (h : Panel Γ v)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Panel Δ (u := u ∘ e) (fun i => v (e i)) :=
  ⟨h.table.pull e k he,fun i => h.bounded (e i)⟩

theorem liftFin (n : α → ℕ) : Panel (Γ.bindFin n) (u := u ∘ Sigma.fst) (fun z => v z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem count : Num Γ (fun i => (v i).arity) := h.table.count

end Panel

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
