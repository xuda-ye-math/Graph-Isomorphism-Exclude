module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Rows

@[expose] public section

/-!
# Top images and lifts for the left request

The visible generators project to the top group in the packet's
second column. Transfer gives that column for any list of cover
elements. Applying the paired kernel routine to the first request
uses its own generators, which can be a proper subgroup.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central


namespace Query

variable (x : Query)

abbrev topMap := x.top.comp x.C.top
abbrev Lift := Lifts x.C.top x.r.left

structure Computed (M : x.Lift) : Prop where
  faithful : Function.Injective x.top
  kernel : M.kernel = Lifts.kernelList x.cover x.top x.C.top x.r.first

theorem input_map (M : x.Lift) :
    (Direct.kernelInput x.C.top x.r M).map x.kernelAction = M.kernel.map x.cover :=
  (List.map_map (l := Direct.kernelInput x.C.top x.r M)
    (f := x.C.top.ker.subtype) (g := x.cover)).symm.trans
    (congrArg (List.map x.cover) (liftList_map _ _ (M.kernel_eq.le.trans inf_le_right)))

end Query

namespace Data

variable {α : Type} {Γ : Context α} {X : α → Query}
    (h : Data Γ X) (hs : ∀ i, listGroup (X i).B = ⊤)

include h hs

theorem top (l : ∀ i, List (X i).H)
    (hl : PermList Γ (fun i => (l i).map (X i).cover)) :
    PermList Γ (fun i => (l i).map (X i).topMap) :=
  Atom.Lift.transfer (fun i => (X i).cover) (fun i => (X i).topMap)
    (fun i => (X i).C.view.faithful) (fun i => (X i).B) l hs
    h.degree h.topDegree h.columns.full h.columns.tops hl

theorem projected (g : ∀ i, (X i).H)
    (hg : Scan.Table Γ (fun i => (X i).cover (g i))) :
    Scan.Table Γ (fun i => (X i).topMap (g i)) := by
  have ht := h.top hs (fun i => [g i]) ((PermList.empty _).cons hg)
  exact ht.get h.topDegree (i := fun _ => ⟨0,by simp⟩) (Num.const Γ 0)

variable (M : ∀ i, (X i).Lift) (hM : ∀ i, (X i).Computed (M i))
include hM

theorem leftKernel : PermList Γ (fun i => (M i).kernel.map (X i).cover) := by
  have ht := h.top hs (fun i => (X i).r.first) h.first
  have hk := ShortRead.Pullback.kernelList (fun i => (X i).cover) (fun i => (X i).top)
    (fun i => (X i).C.view.faithful) (fun i => (hM i).faithful)
    (fun i => (X i).C.top) (fun i => (X i).r.first) h.degree h.topDegree h.first ht
  apply Word.congr hk
  intro i
  dsimp only
  rw [(hM i).kernel]
  rfl

theorem kernelInput : PermList Γ (fun i =>
    (Direct.kernelInput (X i).C.top (X i).r (M i)).map (X i).kernelAction) :=
  Word.congr (h.leftKernel hs M hM)
    (fun i => congrArg (Codec.permutation _).list.put ((X i).input_map (M i)).symm)

end Data
end GI.Quartic.Large.Linear.Jobs.ChartRAM

