module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Head
public import GIMachine.Quartic.Affine.Principal.Below

@[expose] public section

/-!
# Ordered input for one chief refinement

All subgroup generators stay in the ambient permutation action.
The lower node remains fixed throughout the descent.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

variable {α β : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)}
    {B : ∀ i, (M i).NormalNode}


structure Base (Γ : Context α) {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    (u : ∀ i, (M i).G →* Perm (m i)) (B : ∀ i, (M i).NormalNode) : Prop where
  view : ∀ i, Nonempty (Descent.View (M i) (u i))
  degree : Num Γ m
  ambient : PermList Γ (fun i => (M i).gens.map (u i))
  lower : PermList Γ (fun i => (B i).gens.map (u i))

namespace Base

variable (h : Base (M := M) Γ u B)
noncomputable def numbered (h : Base (M := M) Γ u B) (i : α) := Classical.choice (h.view i)

include h

theorem pull {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j z, Δ.val (r j) z = Γ.val j (e z)) :
    Base (M := fun z => M (e z)) Δ (fun z => u (e z)) (fun z => B (e z)) :=
  ⟨fun z => h.view (e z),h.degree.pull e r he,Word.pull h.ambient e r he,
    Word.pull h.lower e r he⟩

theorem reindex (e : β → α) :
    Base (M := fun z => M (e z)) (Γ.reindex e) (fun z => u (e z)) (fun z => B (e z)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (l : α → ℕ) :
    Base (M := fun z => M z.1) (Γ.bindFin l) (fun z => u z.1) (fun z => B z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem member (l : ∀ i, List (M i).G) (g : ∀ i, (M i).G)
    (hl : PermList Γ (fun i => (l i).map (u i)))
    (hg : Scan.Table Γ (fun i => u i (g i))) :
    Num Γ (fun i => bit (g i ∈ listGroup (l i))) := by
  apply (hl.member hg h.degree).congr
  intro i
  rw [listGroup_map,Subgroup.mem_map_iff_mem (h.numbered i).faithful]

end Base
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

