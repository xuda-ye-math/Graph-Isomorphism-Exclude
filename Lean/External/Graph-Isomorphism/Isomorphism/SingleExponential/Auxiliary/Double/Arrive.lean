module

public import Isomorphism.SingleExponential.Auxiliary.Double.Root

@[expose] public section

/-!
# Sending an ordinary subproblem

The first list in the packet and the generators of the entering
frame have exactly the same ordering. The tail starts at the identity.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Double.OrbitEntry

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open Adaptive

variable {P : Type 1} (a : OrbitEntry P) {c : ℕ} (steps : a.Steps c)
    {α : Type} {Γ : Context α} (j : α → Job) (x : ∀ i, Frame history (j i).charged)

theorem arrive (u : Read Γ j) (s : Num Γ (fun i => (j i).degree))
    (b : Num Γ (fun i => 2 ^ (j i).degree))
    (tree : Word Γ (fun i => TreeWire.encode (j i).charged (x i).forest))
    (gens : ∀ i, (x i).l = (j i).listed) (tail : ∀ i, (x i).z = 1) :
    Visible (a.encoding steps) Γ (fun i => a.ordinary (j i) (x i)) := by
  refine ⟨s,b,(Word.bit Γ false).append u.payload,tree,?_⟩
  apply ((Word.bit Γ true).append (Word.append u.labels (Scan.Table.identity s))).congr
  intro i
  change _ = true :: ((Codec.permutation _).list.put ((x i).l.map (j i).u) ++
    (Codec.permutation _).put ((j i).u (x i).z))
  rw [gens,tail]
  erw [map_one (j i).u]
  rfl

end GI.RAM.Auxiliary.SingleExponential.Double.OrbitEntry
