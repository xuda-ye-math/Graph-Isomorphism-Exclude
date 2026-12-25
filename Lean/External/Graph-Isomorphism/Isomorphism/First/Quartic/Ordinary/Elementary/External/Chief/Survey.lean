module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Read

@[expose] public section

/-!
# An observable interface to the finished chief chain
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

open GI.ChiefStep

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)}


/-- The discriminant and the ordered seed of each link use the same ambient
numbering as the two endpoint groups.  No quotient numbering is required. -/
structure Survey (Γ : Context α) (u : ∀ i, (M i).G →* Perm (m i))
    (C : ∀ i, (M i).Chief) : Prop where
  length : Num Γ (fun i => (C i).n)
  levels : ∀ {β : Type} {Δ : Context β} (e : β → α) (a : Γ.Key → Δ.Key),
    (∀ k z, Δ.val (a k) z = Γ.val k (e z)) →
    ∀ j : ∀ z, Fin ((C (e z)).n + 1), Num Δ (fun z => (j z).val) →
    PermList Δ (fun z => ((C (e z)).level (j z)).gens.map (u (e z)))
  links : ∀ {β : Type} {Δ : Context β} (e : β → α) (a : Γ.Key → Δ.Key),
    (∀ k z, Δ.val (a k) z = Γ.val k (e z)) →
    ∀ j : ∀ z, Fin (C (e z)).n, Num Δ (fun z => (j z).val) →
    Scan.Table Δ (fun z => u (e z) ((C (e z)).seed (j z))) ∧
      Num Δ (fun z => bit (Group.IsPerfect (sectionGroup ((C (e z)).lower (j z)).group
        ((C (e z)).upper (j z)).group)))

namespace Survey

variable {C : ∀ i, (M i).Chief} (w : Survey Γ u C)
include w

theorem pull {β : Type} {Δ : Context β} (e : β → α) (a : Γ.Key → Δ.Key)
    (he : ∀ k z, Δ.val (a k) z = Γ.val k (e z)) :
    Survey Δ (M := fun z => M (e z)) (fun z => u (e z)) (fun z => C (e z)) where
  length := w.length.pull e a he
  levels f b hf := w.levels (e ∘ f) (b ∘ a) (fun k z => (hf _ _).trans (he k (f z)))
  links f b hf := w.links (e ∘ f) (b ∘ a) (fun k z => (hf _ _).trans (he k (f z)))

theorem level (j : ∀ i, Fin ((C i).n+1)) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => ((C i).level (j i)).gens.map (u i)) :=
  w.levels id id (fun _ _ => rfl) j hj

theorem seed (j : ∀ i, Fin (C i).n) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => u i ((C i).seed (j i))) :=
  (w.links id id (fun _ _ => rfl) j hj).1

theorem isPerfect (j : ∀ i, Fin (C i).n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit (Group.IsPerfect (sectionGroup ((C i).lower (j i)).group
      ((C i).upper (j i)).group))) :=
  (w.links id id (fun _ _ => rfl) j hj).2

end Survey

variable [∀ i, DecidableEq (P i)] {x : ∀ i, Job (M i)}

variable (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    (refines : Refines) (C : ∀ i, (M i).Chief) (settled : ∀ i, Settled (C i))

include h v refines settled

theorem survey : Survey Γ u C where
  length := count h v refines C settled
  levels e a he := level (h.pull e a he) (fun z => v (e z)) refines
    (fun z => C (e z)) (fun z => settled (e z))
  links e a he j hj :=
    ⟨seed (h.pull e a he) (fun z => v (e z)) refines (fun z => C (e z))
      (fun z => settled (e z)) j hj,
     isPerfect (h.pull e a he) (fun z => v (e z)) refines (fun z => C (e z))
      (fun z => settled (e z)) j hj⟩


end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
