module

public import Isomorphism.LogSquared.LiveRAM.Facts
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Prefix
public import GIMachine.Quartic.Affine.Seed.Input

@[expose] public section

/-! # Decoding the two section lists and the distinguished permutation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {ι : Type} {d : ι → ℕ} {C : ι → Contracts} {rest : ι → Bits}
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build (cover)

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect (prefixWord read_prefix)

abbrev SeedData (Γ : Formula.Context α) (p : α → Site d C) (z : ∀ i, (p i).q.job.Seed) :=
  GI.RAM.First.Quartic.Inflation.Affine.Seed.Input Γ (M := fun i => (p i).q.frame) (fun i => cover (p i).q.frame)
    (fun i => (p i).q.job) z

theorem seed {p : α → Site d C} (data : RawPlay.Read Γ p rest)
    (z : ∀ i, (p i).q.job.Seed) (hn : ∀ i, ¬ Principal (p i).q.frame.action (p i).q.job.f)
    (eq : ∀ i, (p i).z = .perfect (z i) (hn i)) : SeedData Γ p z := by
  obtain ⟨n,l,r,b,_⟩ := read_prefix
    (fun i => (z i).lower.gens.map (cover (p i).q.frame))
    (fun i => (z i).upper.gens.map (cover (p i).q.frame))
    (fun i => cover (p i).q.frame (z i).seed) (fun _ => [])
    (data.payload.congr (by
      intro i
      rw [RawPlay.Pending.payload,eq]
      simp only [prefixWord, List.append_nil, ← List.append_assoc]
      rfl))
  exact ⟨fun i => ⟨GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route.view
    (p i).v (p i).q (p i).points⟩,n,data.data.leaf.perms,l,r,b⟩

end GI.LogSquared.Wide.Wire.LivePlay
end
