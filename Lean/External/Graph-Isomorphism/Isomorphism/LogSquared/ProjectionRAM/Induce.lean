module

public import Isomorphism.LogSquared.ProjectionRAM.ReadOrbit

@[expose] public section

/-! # Locate the image in the numbered orbit by a bounded lookup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Tables GI.RAM.First.Quartic.LabelScheme
namespace LocalRows
variable {G : α → Type} [∀ i, Group (G i)]
    {ρ : ∀ i, RightAction (G i) (Fin (n i))}
    {l : ∀ i, List (G i)} {z : ∀ i, Fin (n i)}

namespace Read
variable (h : Read Γ ρ l z) (hl : ∀ i, listGroup (l i) = ⊤)
include h

theorem table (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (ρ i).toPerm (g i))) :
    Scan.Table Γ (fun i => (Roster.orbit (ρ i) (l i) (hl i) (z i)).action.toPerm (g i)) := by
  let r := fun i => Roster.orbit (ρ i) (l i) (hl i) (z i)
  let b := fun i => (r i).points.length
  let m := fun a : Σ i, Fin (b i) => b a.1
  let t := fun a : Σ i, Fin (b i) => (r a.1).action.toPerm (g a.1) a.2
  let k := fun a : Σ i, Fin (b i) => ((ρ a.1).toPerm (g a.1) ((r a.1).atRow a.2)).val
  have a : Read (Γ.bindFin b) (fun s => ρ s.1) (fun s => l s.1) (fun s => z s.1) :=
    ⟨h.hn.liftFin b,h.hz.liftFin b,h.cols.liftFin b⟩
  have y : Num (Γ.bindFin b) k := (hg.liftFin b).apply
    (j := fun s => (r s.1).atRow s.2) (h.all hl)
  let P := fun (s : Σ i, Fin (b i)) (j : Fin (m s)) => ((r s.1).atRow j).val = k s
  have hit (s : Σ i, Fin (b i)) : P s (t s) :=
    congrArg Fin.val ((r s.1).equivariant s.2 (g s.1)⁻¹)
  apply Scan.table (h.count hl)
  apply firstFin (Γ := Γ.bindFin b) (p := P) ((h.count hl).liftFin b)
    (bit_eq_num (a.all (fun s => hl s.1)) (y.liftFin m)) t hit
  intro s j lt eq
  exact lt.ne (congrArg Fin.val ((r s.1).injective (Fin.ext (eq.trans (hit s).symm))))

end Read
end LocalRows

end GI.LogSquared.ProjectionRAM
end
