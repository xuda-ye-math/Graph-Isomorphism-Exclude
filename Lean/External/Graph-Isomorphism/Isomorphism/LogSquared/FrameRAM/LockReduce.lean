module

public import Isomorphism.LogSquared.FrameRAM.LockKernel

@[expose] public section

/-! # Compress generator lists in faithful ambient coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.Service GI.RAM.First.Affine.Chart Blocks.Sections
namespace Transversal

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    {Y : α → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {n : α → ℕ} (v : ∀ i, G i →* Perm (n i)) (hv : ∀ i, Function.Injective (v i))
    (D : ∀ i, Domain (G i) (Y i)) (s : ∀ i, List (G i))
    (hn : Num Γ n) (h : PermList Γ (fun i => (s i).map (v i)))
include hn hv h in

theorem reduced :
    PermList Γ (fun i => ((D i).reduce (s i)).map (v i)) := by
  apply Word.congr (h.compressed hn)
  intro i
  exact congrArg (Codec.permutation (n i)).list.put
    (GI.RAM.Window.compress_map (v i) (hv i) (D i).member_iff groupMember_spec (s i))

end Transversal

end GI.LogSquared.FrameRAM
end
