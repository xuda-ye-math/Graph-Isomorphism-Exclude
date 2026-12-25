module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Images
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Grid

@[expose] public section

/-!
# The shared rectangular window

Every position in the padded alphabet belongs to one row. Its row
is the first component of its grid address. Empty alphabets require
no divisions: the formula is evaluated only on actual addresses.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.Quartic.Focus

namespace Layer

theorem owner_eq (x : Layer) (a : Fin (x.size * x.width)) :
    Wreath.disjointOwner x.num x.width a = (finProdFinEquiv.symm a).1 := by
  change x.num (x.num.symm (finProdFinEquiv.symm a).1) = _
  exact x.num.apply_symm_apply _

end Layer

namespace Control

variable {α β : Type} {Γ : Context α} {x : α → Layer} (h : Control Γ x)

include h

theorem incidence :
    Word Γ (fun i => (List.ofFn fun j => List.ofFn fun p =>
      decide (Wreath.disjointOwner (x i).num (x i).width p = j) && true).flatten) := by
  let a := fun i => (x i).size
  let b := fun i => a i * (x i).width
  let c := fun z : Σ i, Fin (a i) => b z.1
  have hj := (Num.finIndex Γ a).liftFin c
  have hp := Num.finIndex (Γ.bindFin a) c
  have hw := (h.width.liftFin a).liftFin c
  have ho := first (k := fun z => (x z.1.1).size) (w := Sigma.snd) hw hp
  apply square (f := fun i j p =>
    decide (Wreath.disjointOwner (x i).num (x i).width p = j) && true)
    h.size (h.size.mul h.width)
  apply (sameIndex (i := fun z => (finProdFinEquiv.symm z.2).1) (j := fun z => z.1.2)
    ho hj).congr
  intro z
  simp only [Layer.owner_eq,Bool.and_true,decide_eq_true_eq]

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

variable (S : ∀ i, GeneratorCoset (x i).X.H)
    (hs : PermList Γ (fun i => (S i).generators.map (x i).X.cover))
include hs

theorem upper :
    Column Γ (fun i => (x i).upper (U i) (S i))
      (fun i => ((x i).motion.window ((x i).Xtop (S i))).rows) :=
  ⟨h.data.topDegree,h.size,
    Word.congr (h.projection U hu S hs) (fun i =>
      congrArg (Codec.permutation _).list.put ((x i).upper_list (U i) (S i)).symm),
    Word.congr (h.rows (fun i => (S i).generators) hs) (fun i =>
      congrArg (Codec.permutation _).list.put ((x i).upper_rows (U i) (S i)).symm)⟩

variable (T : ∀ i, GeneratorCoset (x i).X.H)
    (he : ∀ i, (x i).Xtop (S i) = (x i).Xtop (T i))

theorem panel_top :
    Column Γ (fun i => (x i).presentation (U i) (S i))
      (fun i => ((x i).upper (U i) (T i)).action.comp ((x i).motion.panel (he i)).top) :=
  ⟨h.data.topDegree.add (h.size.mul h.width),h.data.topDegree,h.presentation U hu S hs,
    Word.congr (h.projection U hu S hs) (fun i =>
      congrArg (Codec.permutation _).list.put ((x i).panel_top (U i) (S i) (T i) (he i)).symm)⟩

theorem panel_moves :
    Column Γ (fun i => (x i).presentation (U i) (S i))
      (fun i => ((x i).motion.panel (he i)).action) :=
  ⟨h.data.topDegree.add (h.size.mul h.width),h.size.mul h.width,h.presentation U hu S hs,
    Word.congr (h.marks (fun i => (S i).generators) hs) (fun i =>
      congrArg (Codec.permutation _).list.put ((x i).panel_moves (U i) (S i) (T i) (he i)).symm)⟩

end Control
end GI.Quartic.Large.Linear.Jobs.ChartRAM

