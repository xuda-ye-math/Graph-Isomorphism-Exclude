module

public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Deck

@[expose] public section

/-!
# Numbered actions in the cover construction

Access to the action on objects is needed for representatives in
addition to the original generators. Ambient labels always retain
their permutation tables on the original letter set.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM

open Formula First First.Image
open GI.Faithful (Perm)
open GI.Position.Batches First.Quartic.Inflation First.Affine.Chart
open First.Quartic.LabelScheme GI.Auxiliary.SingleExponential.Components.Covering

variable {α : Type} {Γ : Context α} {s t : α → ℕ} {G : α → Type} [∀ i, Group (G i)]

structure Action (Γ : Context α) (π : ∀ i, G i →* Perm (s i))
    {n : α → ℕ} (ρ : ∀ i, RightAction (G i) (Fin (n i))) : Prop where
  count : Num Γ n
  table : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => π (e i) (g i)) →
      Scan.Table Δ (fun i => (ρ (e i)).toPerm (g i))

variable {π : ∀ i, G i →* Perm (s i)} {D : ∀ i, Deck (G i)} {β : Type} {Δ : Context β}
variable {n : α → ℕ} {ρ : ∀ i, RightAction (G i) (Fin (n i))}

theorem Display.shown (a : Display Γ π D) : Action Γ π (fun i => (D i).action) :=
  ⟨a.size,fun u => (a.weaken u).action⟩

namespace Action

variable (a : Action Γ π ρ)
include a

theorem weaken {e : β → α} (u : Inclusion Γ Δ e) :
    Action Δ (fun i => π (e i)) (fun i => ρ (e i)) where
  count := a.count.weaken u
  table v := a.table (e := e ∘ _) ⟨v.port ∘ u.port,fun i z =>
    (v.value _ z).trans (u.value i _)⟩

theorem liftFin (m : α → ℕ) :
    Action (Γ.bindFin m) (fun z => π z.1) (fun z => ρ z.1) :=
  a.weaken ⟨some,fun _ _ => rfl⟩

theorem act (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => π i (g i))) :
    Num Γ (fun i => ((ρ i).act (x i) (g i)).val) := by
  have h := a.table (e := id) ⟨id,fun _ _ => rfl⟩ g hg
  exact ((h.inv a.count).apply (j := x) hx).congr fun i =>
    congrArg Fin.val ((ρ i).inv_toPerm_apply _ _)

theorem same (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val)) :
    Seed.Matches Γ ρ x π := by
  intro β Δ e r he g h hg hh
  have u := a.weaken (e := e) (Δ := Δ) ⟨r,he⟩
  have t := hx.pull e r he
  exact (bit_eq_num (u.act _ t g hg) (u.act _ t h hh)).congr
    fun _ => congrArg bit (propext Fin.val_inj)

theorem trail (d : Display Γ π D) (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val)) :
    PermList Γ (fun i => ((D i).trail (ρ i) (x i)).map (π i)) := by
  have e (i) : Sift.stages (ρ i) (x i) (D i).gens (n i) =
      (D i).trail (ρ i) (x i) := by
    rw [Deck.trail,Sift.orbitReps,Fintype.card_fin]
  have h := Seed.stages ρ x π (fun i => (D i).gens) d.degree a.count d.generators
    (fun i => by rw [e]; simpa only [Fintype.card_fin] using
      Sift.orbitReps_length (ρ i) (x i) (D i).gens) (a.same x hx)
  exact Word.congr h fun i => congrArg (fun l : List (G i) =>
    (Codec.permutation _).list.put (l.map (π i))) (e i)

end Action

end GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM
