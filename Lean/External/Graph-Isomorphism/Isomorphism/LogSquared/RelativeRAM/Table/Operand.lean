module

public import Isomorphism.LogSquared.RelativeRAM.Table.Coordinates

@[expose] public section

/-! # Transporting generators in the original order -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Fiber}
open GI.RAM.ShortRead
variable (a b : ∀ i, (x i).Coset)

theorem map_coset {G : α → Type} [∀ i, Group (G i)] {m n : α → ℕ}
    (u : ∀ i, G i →* Perm (m i)) (v : ∀ i, G i →* Perm (n i))
    (z : ∀ i, GeneratorCoset (G i)) (hm : Num Γ m)
    (map : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => u (e i) (g i)) →
        Scan.Table Δ (fun i => v (e i) (g i)))
    (hz : Word Γ (fun i => Pullback.coset (u i) (z i))) :
    Word Γ (fun i => Pullback.coset (v i) (z i)) := by
  let s := fun i => (z i).generators
  let k := fun i => (s i).length
  obtain ⟨top,t⟩ := Pullback.parts u z hm hz
  have ht := mapped (l := s) (f := fun i => u i) hm top
  have data := map (Δ := Γ.bindFin k) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun i => (s i.1).get i.2) ht
  have len : Num Γ k := top.count.congr fun _ => List.length_map _
  exact Word.append (Atom.Probe.mapTables (l := s) (fun i => v i) len data)
    (map (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => (z i).rep) t)

open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase (hintList)
namespace Coordinates
variable (h : Coordinates Γ x)
    (z : ∀ i, (x i).Coset)
include h

theorem joint_coset (hz : Word Γ (fun i => (x i).coset (z i))) :
    Word Γ (fun i => Pullback.coset ((x i).joint (a i) (b i)) (z i)) :=
  map_coset (fun i => (x i).D.base.action) (fun i => (x i).joint (a i) (b i)) z h.size
    (fun {_ _ e} inc => (h.pull inc).joint_table (fun i => a (e i)) (fun i => b (e i))) hz

theorem letters :
    PermList Γ (fun i => ((x i).raw (a i) (b i)).relations.map
      ((x i).raw (a i) (b i)).onSource) :=
  top_relations (h.shape a b) (hintList _ _ h.size h.head.rels)

theorem operand (hz : Word Γ (fun i => (x i).coset (z i))) :
    Word Γ (fun i => Pullback.coset ((x i).raw (a i) (b i)).onSource
      ((x i).data.operand (Wide.Room.copy (z i)))) := by
  let u := fun i => ((x i).raw (a i) (b i)).onSource
  apply close_word u (fun i => (x i).data.rels 1)
    (fun i => (Wide.Room.copy (z i)).project (Wreath.map (Fin 1) (x i).data.embed))
    (h.shape a b).degree (h.letters a b)
  apply (h.joint_coset a b z hz).congr
  intro i
  simp only [Fiber.joint,Fiber.lift,Wide.Room.copy,Pullback.coset,GeneratorCoset.project,List.map_map]
  rfl

end Coordinates

end GI.LogSquared.Wide.Wire.RelativeRun
end
