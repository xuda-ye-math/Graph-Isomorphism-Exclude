module

public import Isomorphism.LogSquared.FrameRAM.MarkRows

@[expose] public section

/-! # Bound the unfiltered ordered frame scan, including rejected letters -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}
open GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.LogSquared.Positions Support
variable {l : ∀ i, List (a i).v.P.I} {k : α → ℕ}

namespace Book
variable {v : Node} {s : List v.v.P.I} (D : v.Book s)
    {b : ∀ i, (a i).Book (l i)}

theorem alphabet :
    D.vec.rows.length + D.dual.rows.length + 1 ≤ 2^(2*v.z.r+2) := by
  have _ : ∀ i, Finite (v.axes.E i) := v.v.P.fields
  have _ : ∀ i, Finite (v.axes.V i) := fun i => Module.finite_of_finite (v.axes.E i)
  have _ : ∀ i, Finite (v.axes.covectors i) := fun i => Module.finite_of_finite (v.axes.E i)
  let C : v.axes.Catalogue :=
    ⟨D.vec.rows,D.dual.rows,D.vec.all,D.dual.all,D.vec.length.le,D.dual.length.le⟩
  exact C.letters (r := v.z.r) v.v.P.width (Nat.le_of_succ_le v.v.P.count)

theorem Read.frameBound (h : Read Γ b) (scale : Scale Γ a) :
    Num Γ (fun i => (a i).z.t) ∧ ∃ c : α → ℕ, Num Γ c ∧
      ∀ i, ((b i).vec.rows.length + (b i).dual.rows.length + 1)^(4*(a i).z.t+Test.familyCap) ≤ c i := by
  rcases scale with ⟨t,ht⟩ | ⟨u,n,d,f⟩
  · refine ⟨(Num.const Γ t).congr (fun i => (ht i).symm),_,
      Cap.fixed_power ((h.primal.add h.dual).add (Num.const Γ 1)) (4*t+Test.familyCap),?_⟩
    intro i
    rw [ht]
  refine ⟨u,n,d,?_⟩
  intro i
  refine (Nat.pow_le_pow_left (alphabet (b i)) _).trans (le_trans ?_ (f i))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold scanBits FrameTree.pairBits
  omega

end Book

end Node

end GI.LogSquared.FrameRAM
end
