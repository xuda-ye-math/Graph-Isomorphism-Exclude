module

public import Isomorphism.LogSquared.LocalRAM.ChiefRoster

@[expose] public section

/-! # A single update of the normal interval -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

namespace Refinement

open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
open GI.RAM.First.Affine.Chart.Seed
open GI.LogSquared.Wide.BuildChain GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (B U : ∀ i, Level (v i))
    (hn : Num Γ (fun i => (v i).n))
    (hg : PermList Γ (fun i => (s i).map (v i).act))
    (hb : Given Γ v B) (hu : Given Γ v U)

section One
variable (w : Atom.View) (l : List w.G) (hl : listGroup l = ⊤) (A : Level w)

theorem scan_append (a b : List w.G) (Z : Level w) :
    BuildChain.scan w.D l hl A (a ++ b) Z =
      BuildChain.scan w.D l hl A b (BuildChain.scan w.D l hl A a Z) := by
  induction a generalizing Z with
  | nil => simp only [List.nil_append,BuildChain.scan]
  | cons g a ih =>
    rw [List.cons_append,BuildChain.scan,BuildChain.scan]
    split <;> exact ih _

theorem belongs (Z : Level w) (g : w.G) :
    w.act g ∈ listGroup (Z.gens.map w.act) ↔ g ∈ Z.group := by
  rw [listGroup_map,Subgroup.mem_map_iff_mem w.faithful,Z.generated]

end One

include hn hg hb hu in
theorem once (g : ∀ i, (v i).G) (hg' : Scan.Table Γ (fun i => (v i).act (g i))) :
    Given Γ v (fun i => BuildChain.scan (v i).D (s i) (hs i) (B i) [g i] (U i)) := by
  have extend := grow v s hs B g hn hg hb hg'
  have upper : Num Γ (fun i => bit (g i ∈ (U i).group)) :=
    (hu.member hg' hn).congr
      (fun i => congrArg bit (propext (belongs (v i) (U i) (g i))))
  have lower : Num Γ (fun i => bit (g i ∈ (B i).group)) :=
    (hb.member hg' hn).congr
      (fun i => congrArg bit (propext (belongs (v i) (B i) (g i))))
  apply Word.congr (Word.iteEq upper (Num.const _ 1)
    (Word.iteEq lower (Num.const _ 1) hu extend) hu)
  intro i
  by_cases ht : g i ∈ (U i).group <;> by_cases hl : g i ∈ (B i).group <;>
    simp [bit_eq,BuildChain.scan,ht,hl]

end Refinement

end GI.LogSquared.Wide.Wire.TablesRun
end
