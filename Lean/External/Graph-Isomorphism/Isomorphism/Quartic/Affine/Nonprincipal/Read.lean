module

public import Isomorphism.Quartic.Affine.Nonprincipal.Perfect
public import GIMachine.First.Labels.Transform
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Data

@[expose] public section

/-!
# Reading the lower and upper nodes and the chosen atom

Each field is read in the original action. The affine packet is
preserved as the final suffix of the perfect-branch input.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Image GI.RAM.Quartic.Aligned.Common

variable {i : ℕ} {α : Type} {Γ : Context α}

theorem PerfectCase.read (f : α → PerfectCase i) (h : Word Γ (fun a => (f a).input)) :
    Num Γ (fun a => (f a).N) ∧
    Data Γ (M := fun a => (f a).M) (fun a => (f a).u) (fun a => (f a).x) ∧
    PermList Γ (fun a => (f a).w.lower.gens.map (f a).u) ∧
    PermList Γ (fun a => (f a).w.upper.gens.map (f a).u) ∧
    Scan.Table Γ (fun a => (f a).u (f a).w.seed) := by
  simp only [PerfectCase.input, seedBytes, List.append_assoc] at h
  obtain ⟨hl,h⟩ := Fields.split h
  obtain ⟨hu,h⟩ := Fields.split h
  obtain ⟨hs,h⟩ := Fields.split h
  obtain ⟨hn,h⟩ := Labels.readNat h
  exact ⟨hn,Data.read h,hl,hu,hs⟩

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
