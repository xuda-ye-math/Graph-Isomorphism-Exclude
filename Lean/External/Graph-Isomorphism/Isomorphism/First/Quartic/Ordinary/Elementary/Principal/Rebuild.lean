module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Ready

@[expose] public section

/-!
# Reconstructing an omitted cell by a shifted companion
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Response

open GI.RAM GI.RAM.Formula GI.Faithful GI.RAM.First GI.RAM.First.Image
open GI.RAM.ShortRead GI.Quartic.Large.Linear

variable {α : Type} {Γ : Formula.Context α} {G : α → Type} [∀ i, Group (G i)]
    {n k : α → ℕ} (f : ∀ i, G i →* Perm (n i))

open GI.Abelian.Types GI.RAM.First.Quartic.Inflation

theorem rebuild (x : ∀ i, G i) (b c : ∀ i, GI.Tables.Answer (G i))
    (hn : Num Γ n) (hx : Scan.Table Γ (fun i => f i (x i)))
    (hb : Word Γ (fun i => Jobs.response (f i) (b i)))
    (hc : Word Γ (fun i => Jobs.response (f i) (c i))) :
    Word Γ (fun i => Jobs.response (f i) (Sparse.rebuild (x i) (b i) (c i))) := by
  let y := fun i => ((b i).getD ⟨[],1⟩).rep⁻¹ * x i
  have hy : Scan.Table Γ (fun i => f i (y i)) := by
    apply Word.congr (((parts f b hn hb).2.inv hn).mul hx hn)
    intro i
    simp only [y,map_mul,map_inv]
  have hs := Solvable.shift f (fun i => MonoidHom.id (G i)) y c hn hy hc
  apply (hb.iteTop hs (Word.bit Γ false)).congr
  intro i
  dsimp only [y]
  cases b i <;> rfl

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Response

