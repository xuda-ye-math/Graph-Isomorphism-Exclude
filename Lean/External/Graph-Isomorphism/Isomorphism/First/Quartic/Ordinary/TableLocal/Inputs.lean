module

public import Isomorphism.First.Quartic.Ordinary.TableLocal.Forward

@[expose] public section

/-!
# Two synchronized coset lists for each short question

The counted lists of projected generators have a common semantic
source. Reading them under the same list index reveals both parts
of each base coordinate. No element or label is reordered.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.TableLocal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

open GI.Faithful.Packet (rowsCodec)

def shown {A : Type} [Group A] {s q : ℕ} (z : GeneratorCoset A)
    (f : A → Row s q) : Rows s q := (z.generators.map f,f z.rep)

section One

variable {d s : ℕ} {G : Type} [Group G] (R : Numbered d s G)
    (S : Split R) (w : Tables.Question d G)
    (z : GeneratorCoset w.problem.Source)

theorem sourceTop_eq :
    Packet.rows ((z.project (Table.forward R w)).project (Table.request R w).first) =
      shown z (sourceTop R w) := by
  simp only [shown,Packet.rows,GeneratorCoset.project]
  erw [List.map_map,List.map_map]
  rfl

theorem sourceTail_eq :
    Packet.rows ((z.project (Table.forward R w)).project (Table.request R w).second) =
      shown z (sourceTail w) := by
  simp only [shown,Packet.rows,GeneratorCoset.project]
  erw [List.map_map,List.map_map]
  rfl

theorem targetTop_eq :
    Packet.rows (((z.project (S.send w)).project (Table.forward S.head (S.rebase w))).project
      (S.request w).first) = shown z (targetTop R S w) := by
  simp only [shown,Packet.rows,GeneratorCoset.project]
  erw [List.map_map,List.map_map,List.map_map]
  rfl

theorem targetTail_eq :
    Packet.rows (((z.project (S.send w)).project (Table.forward S.head (S.rebase w))).project
      (S.request w).second) = shown z (targetTail R S w) := by
  simp only [shown,Packet.rows,GeneratorCoset.project]
  erw [List.map_map,List.map_map,List.map_map]
  rfl

end One

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {R : ∀ i, Numbered (d i) (s i) (G i)} {S : ∀ i, Split (R i)}
    {w : ∀ i, Tables.Question (d i) (G i)}

namespace Visible

variable (h : Visible Γ R S w)

include h

theorem sendCoset (z : ∀ i, GeneratorCoset (w i).problem.Source)
    (ht : ShortRead.Rows Γ (fun i => shown (z i) (sourceTop (R i) (w i))))
    (hl : ShortRead.Rows Γ (fun i => shown (z i) (sourceTail (w i)))) :
    Word Γ (fun i => (rowsCodec (S i).b (w i).problem.q).put
      (shown (z i) (targetTop (R i) (S i) (w i)))) ∧
    Word Γ (fun i => (rowsCodec ((S i).t + (w i).extra.degree) (w i).problem.q).put
      (shown (z i) (targetTail (R i) (S i) (w i)))) := by
  let xs := fun i => (z i).generators
  let n := fun i => (xs i).length
  have hn : Num Γ n := ht.count.congr fun _ => List.length_map _
  have t := ShortRead.Rows.mapped (l := xs) (f := fun i => sourceTop (R i) (w i)) ht
  have l := ShortRead.Rows.mapped (l := xs) (f := fun i => sourceTail (w i)) hl
  obtain ⟨xt,xl⟩ := (h.liftFin n).sendRow (fun a => (xs a.1).get a.2) t l
  obtain ⟨yt,yl⟩ := h.sendRow (fun i => (z i).rep) ht.rep hl.rep
  exact ⟨transmit xs (fun i => (z i).rep) (fun i => targetTop (R i) (S i) (w i))
      h.blocks hn xt yt,
    transmit xs (fun i => (z i).rep) (fun i => targetTail (R i) (S i) (w i))
      h.blocks hn xl yl⟩

end Visible

end GI.Quartic.OrdinaryRAM.TableLocal
