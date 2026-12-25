module

public import Isomorphism.LogSquared.FactorRAM.Pairs

@[expose] public section

/-! # First matches in the two ordered searches -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

open GI.Abelian.Realize

open GI.Quartic.Large.Linear.Engine.Order (binary_order)
open GI.RAM.First.Quartic.Inflation.Affine.Principal (equal_num)

namespace Small

open GI.Tables.Label.Decode
open GI.RAM.First.Atom.General.Paired (view)

variable {m : ℕ}

structure ScanList (Γ : Formula.Context α) (v : α → Atom.View) (s : ∀ i, List (v i).G) : Prop where
  degree : Num Γ (fun i => (v i).n)
  data : PermList Γ (fun i => (s i).map (v i).act)

def Test (Γ : Formula.Context α) (v : α → Atom.View) (s : ∀ i, List (v i).G)
    (q : ∀ i, (v i).G → Bool) : Prop :=
  Num (Γ.bindFin fun i => (s i).length)
    (fun z => bit (q z.1 ((s z.1).get z.2) = true))

variable {v : α → Atom.View} {s : ∀ i, List (v i).G}
    {q : ∀ i, (v i).G → Bool}

namespace ScanList
variable (h : ScanList Γ v s)
include h

theorem reindex {β : Type} (e : β → α) : ScanList (Γ.reindex e)
    (fun i => v (e i)) (fun i => s (e i)) := ⟨h.degree.reindex e,h.data.reindex e⟩

theorem miss (t : Test Γ v s q) :
    Num Γ (fun i => bit ((s i).find? (q i) = none)) :=
  find_none (l := s) (q := q) (Atom.Probe.length v s h.data) t

theorem hit (t : Test Γ v s q) (x : ∀ i, (v i).G)
    (hx : ∀ i, (s i).find? (q i) = some (x i)) :
    Scan.Table Γ (fun i => (v i).act (x i)) := by
  obtain ⟨j,hj,he⟩ := find_some (l := s) (q := q) (Atom.Probe.length v s h.data) t hx
  apply Word.congr (Atom.Probe.get (l := s) (f := fun i => (v i).act) h.data h.degree
    (i := j) hj)
  intro i
  exact congrArg (fun a => (Codec.permutation (v i).n).put ((v i).act a)) (he i)

theorem seven : Test Γ v s (fun _ => SmallAlt.sevenTest) := by
  let n := fun i => (s i).length
  apply (torsion (fun z : Σ i, Fin (n i) => v z.1) (h.degree.liftFin n)
    (fun z => (s z.1).get z.2) (Atom.Probe.read v s h.degree h.data) 7).congr
  intro z
  simp only [SmallAlt.sevenTest,decide_eq_true_eq]

theorem three (c : SmallAlt.Plan m) (x : ∀ i, (v i).G)
    (hx : Scan.Table Γ (fun i => (v i).act (x i))) :
    Test Γ v s (fun i => c.trial (v i).D (x i)) := by
  let n := fun i => (s i).length
  exact trial (fun z : Σ i, Fin (n i) => v z.1) (h.degree.liftFin n) c
    (fun z => x z.1) (fun z => (s z.1).get z.2)
    (hx.liftFin n) (Atom.Probe.read v s h.degree h.data)

end ScanList

end Small

end GI.LogSquared.Wide.Wire.FactorPlay
end
