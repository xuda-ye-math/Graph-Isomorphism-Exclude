module

public import Isomorphism.LogSquared.FrameRAM.ShelfTests

@[expose] public section

/-! # Intersect the kernel coset with the tests in their original order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay
open Blocks
namespace Shelf

variable {c : α → Book}

open Coupling
variable (h : View Γ c)
    {F : ∀ i, ∀ q : Pair (c i).G, q.Reply}
    (s : PrefixRead.Service Γ (fun i => (c i).act) F)
    (ks : ∀ i, List (c i).G) (hk : PermList Γ (fun i => (ks i).map (c i).act))
    (g : ∀ i, (c i).H) (hg : Scan.Table Γ (fun i => (c i).perm (g i)))
include h

def Book.constraints (a : Book) (u : a.H) :=
  (List.finRange a.m).flatMap (test a.D a.P a.table u)

include hg in
theorem View.column :
    Archive.Visible Γ (fun i => (c i).reply) (fun i => (c i).constraints (g i)) := by
  let l := fun i => List.finRange (c i).m
  have inc : Inclusion Γ (Γ.bindFin fun i => (l i).length) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  refine Archive.flatMap l (fun i => test (c i).D (c i).P (c i).table (g i))
    (h.count.congr fun _ => List.length_finRange.symm) ?_
  exact (h.pull inc).tests (fun t => g t.1) (fun t => (l t.1).get t.2)
    (hg.liftFin _) ((Num.finIndex Γ (fun i => (l i).length)).congr fun _ => by
      simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast])

abbrev Book.answer (a : Book) (f : ∀ q : Pair a.G, q.Reply) (k : List a.G) (u : a.H) :=
  (branch a.D a.P (List.finRange a.m) a.table k a.τ u).run f

include hg s hk in
theorem View.branch :
    Word Γ (fun i => (c i).reply ((c i).answer (F i) (ks i) (g i))) := by
  have data := h.column g hg
  exact s.chain (fun i => some ⟨ks i,(c i).τ (g i)⟩)
    (fun i => (c i).constraints (g i)) ((Word.bit Γ true).append (Word.append hk hg))
    data.count data.entries

end Shelf

end GI.LogSquared.FrameRAM
end
