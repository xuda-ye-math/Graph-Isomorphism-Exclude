module

public import Isomorphism.LogSquared.FrameRAM.SummandScan
public import Isomorphism.LogSquared.MatchRAM.Fibers

@[expose] public section

/-! # Access to arbitrary simple factors by their computed addresses -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire
namespace Plan
variable (p : Plan) (j : p.I)

theorem address : Roster.rank p.sites j = (p.number.symm j).val := by
  let k := (p.number.symm j).cast p.count.symm
  have h : p.sites.rows.get k = j := by
    exact (List.get_ofFn p.index k).trans (p.number.apply_symm_apply j)
  exact (congrArg (Roster.rank p.sites) h.symm).trans (Roster.rank_at p.sites k)

abbrev ideal := p.kernel (p.number.symm j)

theorem ideal_eq : listGroup (p.ideal j) = (p.projection j).ker := by
  rw [ideal,p.generated,show p.index (p.number.symm j) = j from p.number.apply_symm_apply j]

abbrev display : ModelPlay.Presentation :=
  ⟨p.T j,inferInstance,inferInstance,p.table j⟩

abbrev deck := MatchPlay.Deck.full (p.display j)

def entry (k : Fin (p.display j).n) : p.v.G :=
  (p.lifts j).get (k.cast (List.length_map (p.projection j)))

theorem atEntry (k : Fin (p.display j).n) :
    p.projection j (p.entry j k) = (p.display j).rows.get k := by
  have e {A B : Type} (f : A → B) (l : List A) (t : Fin (l.map f).length) :
      f (l.get (t.cast (List.length_map f))) = (l.map f).get t := by
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  exact e _ _ k

theorem rank_entry (k : Fin (p.display j).n) :
    (p.display j).rank (p.projection j (p.entry j k)) = k := by
  rw [atEntry]
  exact (p.display j).rank.apply_symm_apply k

def lift (x : p.T j) := p.entry j ((p.display j).rank x)

theorem section_eq (x : p.T j) : p.projection j (p.lift j x) = x := by
  apply (p.display j).rank.injective
  exact p.rank_entry j _

end Plan

structure Access (Γ : Formula.Context α) (p : α → Plan) (j : ∀ i, (p i).I) : Prop where
  degree : Num Γ (fun i => (p i).v.n)
  lifts : PermList Γ (fun i => ((p i).lifts (j i)).map (p i).v.act)
  kernel : PermList Γ (fun i => ((p i).ideal (j i)).map (p i).v.act)

namespace Inputs
variable {p : α → Plan} {main : CFSG} (h : Inputs Γ main p)
include h

theorem access {c : α → ℕ} (hc : Num Γ c)
    (j : ∀ i, (p i).I) (hj : Num Γ (fun i => Roster.rank (p i).sites (j i)))
    (hb : ∀ i, Nat.card ((p i).T (j i)) ≤ c i) : Access Γ p j := by
  let _ := Clock.short main
  let k := fun i => (p i).number.symm (j i)
  have hk : Num Γ (fun i => (k i).val) := hj.congr fun i => (p i).address _
  have e (i : α) : (p i).index (k i) = j i := (p i).number.apply_symm_apply _
  refine ⟨h.degree,?_,kernel h hk⟩
  apply Word.congr (scan h hc hk (fun i => by rw [e]; exact hb i))
  intro i
  dsimp only
  rw [e]

end Inputs

end Summand

end Node

end GI.LogSquared.FrameRAM
end
