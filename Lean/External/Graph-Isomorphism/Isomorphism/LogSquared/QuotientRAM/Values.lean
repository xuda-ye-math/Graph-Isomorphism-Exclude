module

public import Isomorphism.LogSquared.QuotientRAM.Pick

@[expose] public section

/-! # Projecting a list of generators and restoring the denominator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Piece
variable {c} (P : Piece c)

abbrev lowList : List P.group := P.job.relations

def outputList (i j : P.Index) (s : List P.group) : List P.group :=
  s.map (P.liftPair i j) ++ P.lowList

theorem output_exact (i j : P.Index) (s : List P.group) :
    listGroup (P.outputList i j s) =
      ((P.image s).map (P.keep i j)).comap P.projection := by
  have projected : (listGroup (s.map (P.liftPair i j))).map P.projection =
      (P.image s).map (P.keep i j) := by
    unfold image
    rw [← listGroup_map,← listGroup_map,← listGroup_map,List.map_map,List.map_map]
    exact congrArg listGroup (List.map_congr_left fun g _ => P.cut i j g)
  have low : listGroup P.lowList = P.projection.ker :=
    P.job.kernel_generated
  rw [outputList,listGroup_append,← projected,Subgroup.comap_map_eq]
  exact congrArg (listGroup (s.map (P.liftPair i j)) ⊔ ·) low

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (p : ∀ i, Piece (z i)) (h : Given p Γ) (a b : ∀ i, (p i).Index)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))

include h ha hb

theorem pair_table (g : ∀ i, (p i).group)
    (hg : Scan.Table Γ (fun i => (p i).action (g i))) :
    Scan.Table Γ (fun i => (p i).action ((p i).liftPair (a i) (b i) (g i))) := by
  have first := selection_table p h g hg a ha
  have second := selection_table p h g hg b hb
  apply Word.congr (Word.iteEq ha hb first (first.mul second h.cover.degree))
  intro i
  by_cases e : a i = b i
  · simp only [liftPair,e,ite_true]
  · simp only [liftPair,Fin.val_inj,e,ite_false,map_mul]

theorem pair_list (s : ∀ i, List (p i).group)
    (hs : PermList Γ (fun i => (s i).map (p i).action)) :
    PermList Γ (fun i => ((p i).outputList (a i) (b i) (s i)).map (p i).action) := by
  let k := fun i => (s i).length
  let d := fun i (g : (p i).group) => (p i).action ((p i).liftPair (a i) (b i) g)
  have hk : Num Γ k := hs.count.congr (fun _ => List.length_map _)
  have all := Atom.Probe.entries (l := s) (f := fun i => (p i).action) hs h.cover.degree
  have rows := pair_table (fun w : Σ i, Fin (k i) => p w.1) (liftFin p h k)
    (fun w => a w.1) (fun w => b w.1) (ha.liftFin k) (hb.liftFin k)
    (fun w => (s w.1).get w.2) all
  have projected := Atom.Probe.mapTables (l := s) d hk rows
  have low := GI.RAM.First.Affine.Chart.Seed.relations (fun i => (p i).job) (base h.cover)
  apply Word.congr (projected.append low)
  intro i
  simp only [outputList,List.map_append,List.map_map]
  rfl

end Piece

end GI.LogSquared.QuotientChief
end
