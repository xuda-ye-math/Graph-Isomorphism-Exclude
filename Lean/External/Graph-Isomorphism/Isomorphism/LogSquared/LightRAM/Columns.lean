module

public import Isomorphism.LogSquared.LightRAM.Wire
public import GIMachine.Quartic.Elimination.Frame

@[expose] public section

/-! # Access to storage columns over a nontrivial extension -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.RAM.Quartic GI.Faithful
open Mixed.Replay (wrap receipts)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}


namespace Wire

variable {m n : α → ℕ} (f : ∀ i, Fin (n i) → Fin (m i) → (x i).B.F)

theorem column (size : Num Γ (fun i => (x i).B.k)) (hm : Num Γ m)
    (data : Word Γ (fun i => Elimination.rows ((x i).probes (m i)) (List.ofFn (f i))))
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Elimination.row ((x i).probes (m i)) (f i (j i))) := by
  let r := fun i => (j i).cast (List.length_ofFn (f := f i)).symm
  have hc : Num Γ (fun i => ((x i).probes (m i)).length) :=
    (hm.mul size).congr fun i => (Packet.probes_length _ _).symm
  refine (Elimination.row_at (p := fun i => (x i).B.p)
    (V := fun i => Fin (m i) → (x i).B.F) (cs := fun i => (x i).probes (m i))
    (xs := fun i => List.ofFn (f i)) hc data (i := r) hj).congr ?_
  intro i
  simp only [r,List.get_eq_getElem,List.getElem_ofFn,Fin.val_cast]

variable (h : Wire Γ x) (size : Num Γ (fun i => (x i).B.k))
include h size

theorem coefficientAt (j : ∀ i, Fin (x i).N.m) (k : ∀ i, Fin (x i).N.n)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (x i).vector ((x i).coefficient (j i) (k i))) := by
  have data := Archive.Records.index (f := id) (n := fun i => (x i).N.m)
    (xs := fun i => (x i).columns) h.coefficientTable j hj
  exact column (x := x) (fun i k => (x i).N.b.equivFun ((x i).coefficient (j i) k))
    size h.n data k hk

theorem imageAt (d : Num Γ (fun i => (x i).dim))
    (k : ∀ i, Fin (x i).N.n) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => Elimination.row ((x i).probes (x i).dim)
      ((x i).frame ((x i).N.b (k i)))) :=
  column (x := x) (fun i j => (x i).frame ((x i).N.b j)) size d h.images k hk

end Wire

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
