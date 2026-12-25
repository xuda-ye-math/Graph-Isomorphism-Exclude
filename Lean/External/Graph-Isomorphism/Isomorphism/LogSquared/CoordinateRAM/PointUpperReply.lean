module

public import Isomorphism.LogSquared.CoordinateRAM.PointUpperRows

@[expose] public section

/-! # Recover the projected word from any faithful encoding of the lifted answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

def Report (Γ : Formula.Context α) (x : α → PointBoard)
    (z : ∀ i, (x i).Reply) : Prop :=
  ∃ n : α → ℕ, ∃ f : ∀ i, (x i).upper →* Perm (n i),
    (∀ i, Function.Injective (f i)) ∧ Num Γ n ∧
    PermList Γ (fun i => (x i).sources.map (f i)) ∧
    Word Γ (fun i => Solvable.reply (f i) (z i))

theorem Tests.observe (h : Tests Γ x) (hs : Num Γ (fun i => (x i).s.length))
    {z : ∀ i, (x i).Reply} (r : Report Γ x z) :
    Word Γ (fun i => Solvable.reply (x i).lower (z i)) := by
  obtain ⟨n,f,inj,hn,hf,hz⟩ := r
  have len := Atom.Probe.count (l := fun i => (x i).sources) (f := fun i => ⇑(f i)) hf
  have k : Num Γ (fun i => (x i).D.kernel.length) := by
    apply (len.sub hs).congr
    intro i
    rw [sources_length,Nat.add_sub_cancel_left]
  have g : PermList Γ (fun i => (x i).s.map (x i).ground) := h.moves hs
  have table := g.append (identities h.degree k)
  refine transferReply f (fun i => (x i).lower) inj (fun i => (x i).sources)
    (fun i => (x i).sources_top) hn h.degree hf ?_ z hz
  apply Word.congr table
  intro i
  exact congrArg (Codec.permutation _).list.put (x i).sources_lower.symm

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
