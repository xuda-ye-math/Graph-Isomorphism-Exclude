module

public import GIMachine.Quartic.Affine.Seed.Displacement
public import GIMachine.Quartic.Affine.Nonprincipal.Window
public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Columns

@[expose] public section

/-!
# Local orbit tests without quotient coordinates

Two ambient displacements represent the same local point if their
difference is fixed by the lifted simple factor. The same test,
against the transported target, identifies successful transporters.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m} {x : Job M}
    (w : x.Seed)

abbrev source (j : w.Row) := w.source (Origin w) (w.index.symm j)
abbrev target (k : w.Row) := w.target (Origin w) (w.index.symm k)

theorem source_iff (j : w.Row) (g k : Loop w) :
    offset w j g - offset w j k ∈ w.system.window (Origin w) ↔
      (w.localAction (Origin w)).act (source w j) g =
        (w.localAction (Origin w)).act (source w j) k := by
  rw [source,source_eq,source_eq,Submodule.mkQ_apply,Submodule.mkQ_apply,
    Submodule.Quotient.eq]

theorem target_iff (j k : w.Row) (g : Loop w) :
    offset w j g - aim w k ∈ w.system.window (Origin w) ↔
      (w.localAction (Origin w)).act (source w j) g = target w k := by
  rw [source,target,source_eq,target_eq,Submodule.mkQ_apply,Submodule.mkQ_apply,
    Submodule.Quotient.eq]

end One

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)

include h hx

theorem sourceTest (j : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val)) :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ
      (fun a => (w a).localAction (Origin (w a))) (fun a => source (w a) (j a))
      (fun a => (u a).comp (Loop (w a)).subtype) := by
  intro β Δ e r he g k hg hk
  have ht := h.pull e r he
  have hd := hx.pull e r he
  have hv := ht.offsetWord hd (fun z => j (e z)) (hj.pull e r he) g hg
  have hu := ht.offsetWord hd (fun z => j (e z)) (hj.pull e r he) k hk
  apply (ht.window hd _ (Elimination.sub_row hd.prime hv hu)).congr
  intro z
  exact congrArg bit (propext (source_iff (w (e z)) (j (e z)) (g z) (k z)))

theorem targetTest (j k : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val))
    (hk : Num Γ (fun a => (k a).val)) :
    Nonprincipal.Direct.Hits Γ
      (fun a => (w a).localAction (Origin (w a))) (fun a => source (w a) (j a))
      (fun a => target (w a) (k a)) (fun a => (u a).comp (Loop (w a)).subtype) := by
  intro β Δ e r he g hg
  have ht := h.pull e r he
  have hd := hx.pull e r he
  have hv := ht.offsetWord hd (fun z => j (e z)) (hj.pull e r he) g hg
  have hu := ht.aimWord hd (fun z => k (e z)) (hk.pull e r he)
  apply (ht.window hd _ (Elimination.sub_row hd.prime hv hu)).congr
  intro z
  exact congrArg bit (propext (target_iff (w (e z)) (j (e z)) (k (e z)) (g z)))

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
