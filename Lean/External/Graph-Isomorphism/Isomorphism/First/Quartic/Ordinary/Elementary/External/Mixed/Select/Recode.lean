module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Pass

@[expose] public section

/-!
# Recovering a two-block table from the point action

For a kernel computation temporarily discard the ordered-position
prefix. A paired sift with the same complete list of generators
recovers the original table after the computation, including any
outer action that the kernel algorithm did not need to read.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

section

variable {α : Type} {Γ : Formula.Context α} {H : α → Type} [∀ i, Group (H i)]
    {n b : α → ℕ} (u : ∀ i, H i →* Perm (n i)) (v : ∀ i, H i →* Perm (b i))
    (hu : ∀ i, Function.Injective (u i)) (hv : ∀ i, Function.Injective (v i))
    (s : ∀ i, List (H i)) (hs : ∀ i, listGroup (s i) = ⊤)
    (hn : Num Γ n) (hb : Num Γ b)
    (hsu : PermList Γ (fun i => (s i).map (u i)))
    (hsv : PermList Γ (fun i => (s i).map (v i)))

include hu hv hs hn hb hsu hsv in
theorem recode : Convert Γ u v := by
  refine ⟨hn,?_⟩
  intro β Δ e r he g hg
  have ha := Pullback.preimage (G := fun z => H (e z)) (H := fun z => H (e z))
    (fun z => v (e z)) (fun z => u (e z)) (fun z => hv (e z)) (fun z => hu (e z))
    (fun _ => MonoidHom.id _) (fun z => s (e z))
    (hb.pull e r he) (hn.pull e r he) (Word.pull hsv e r he) (Word.pull hsu e r he)
    g hg
  apply Word.congr ha
  intro z
  have hh : g z ∈ (listGroup (s (e z))).map (MonoidHom.id _) := by
    rw [hs,Subgroup.map_id]
    exact Subgroup.mem_top _
  have eq : Lifts.preimage (v (e z)) (u (e z)) (MonoidHom.id _) (s (e z)) (g z) = g z :=
    (Lifts.preimage_spec _ _ (hv _) (hu _) _ _ _ hh).2
  dsimp only
  rw [eq]

end

namespace Pass

variable (x : Pass)

abbrev point := x.a.v.permCongrHom.toMonoidHom.comp x.ρ.toPerm

theorem faithful_point : Function.Injective x.point :=
  x.a.v.permCongrHom.injective.comp x.faithful

theorem point_eq : x.point = (back x.a.R x.a.v).comp x.H.subtype :=
  back_restrict x.a.R x.a.v x.H.subtype x.H.subtype_injective

end Pass

namespace Known

variable {α : Type} {Γ : Formula.Context α} {x : α → Pass} (h : Known Γ x)
include h

theorem project : Convert Γ (fun i => (x i).u) (fun i => (x i).point) := by
  refine ⟨h.scene.degree,?_⟩
  intro β Δ e r he g hg
  simp only [Pass.point_eq]
  exact Slots.suffix (p := fun z => Ordered.outer (x (e z)).a.w (x (e z)).a.d (g z).val)
    (h.scene.count.pull e r he) (h.scene.width.pull e r he) hg

theorem extend : Convert Γ (fun i => (x i).point) (fun i => (x i).u) :=
  recode _ _ (fun i => (x i).faithful_point) (fun i => (x i).injective)
    (fun i => internal (x i).s) (fun _ => internal_generated _)
    h.scene.width h.scene.degree (h.project.list _ h.internal_gens) h.internal_gens

end Known
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

