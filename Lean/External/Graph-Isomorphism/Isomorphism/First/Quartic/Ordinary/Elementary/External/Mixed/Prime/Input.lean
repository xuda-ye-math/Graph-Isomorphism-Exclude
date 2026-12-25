module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Job

@[expose] public section

/-!
# Prime-field rows of the vector and coefficient actions
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

/-- The input actions are read by basis vector. No basis of the
endomorphism space and no resulting transporter is part of this interface. -/
structure Seen (Γ : Context α) (x : α → Job) : Prop where
  prime : Num Γ (fun i => (x i).B.p)
  n : Num Γ (fun i => (x i).N.n)
  m : Num Γ (fun i => (x i).N.m)
  source : Word Γ (fun i => (x i).row (x i).N.x)
  target : Word Γ (fun i => (x i).row (x i).N.y)
  coeffAt : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
    ∀ (r : ∀ i, Fin (x (e i)).N.m) (s : ∀ i, Fin (x (e i)).N.n),
      Num Δ (fun i => (r i).val) → Num Δ (fun i => (s i).val) →
        Word Δ (fun i => (x (e i)).row ((x (e i)).coefficient (r i) (s i)))
  actionAt : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
    ∀ (g : ∀ i, (x (e i)).N.A.ambient) (s : ∀ i, Fin (x (e i)).N.n),
      Scan.Table Δ (fun i => (x (e i)).amb (g i)) → Num Δ (fun i => (s i).val) →
        Word Δ (fun i => (x (e i)).row ((x (e i)).action (g i) (s i)))

namespace Seen

variable (h : Seen Γ x)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Seen Δ (x ∘ e) :=
  ⟨h.prime.pull e k he,h.n.pull e k he,h.m.pull e k he,h.source.pull e k he,
    h.target.pull e k he,
    fun f r hf => h.coeffAt (e ∘ f) (r ∘ k) (fun j i => (hf _ _).trans (he j (f i))),
    fun f r hf => h.actionAt (e ∘ f) (r ∘ k) (fun j i => (hf _ _).trans (he j (f i)))⟩

theorem reindex (e : β → α) : Seen (Γ.reindex e) (x ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (l : α → ℕ) : Seen (Γ.bindFin l) (x ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem coefficient (j : ∀ i, Fin (x i).N.m) (k : ∀ i, Fin (x i).N.n)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (x i).row ((x i).coefficient (j i) (k i))) :=
  h.coeffAt id id (fun _ _ => rfl) j k hj hk

theorem action (g : ∀ i, (x i).N.A.ambient) (k : ∀ i, Fin (x i).N.n)
    (hg : Scan.Table Γ (fun i => (x i).amb (g i))) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (x i).row ((x i).action (g i) (k i))) :=
  h.actionAt id id (fun _ _ => rfl) g k hg hk

end Seen

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

