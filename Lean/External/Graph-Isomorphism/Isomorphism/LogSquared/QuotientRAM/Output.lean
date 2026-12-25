module

public import Isomorphism.LogSquared.QuotientRAM.Orbit

@[expose] public section

/-! # Writing every conjugate as permutations in the input degree -/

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

open GI.RAM.Quartic.Aligned.Common

namespace Piece
variable {c} (P : Piece c)

def label (s : List P.group) := (Codec.permutation m).list.put (s.map P.action)

def answer (v : List (List P.group)) := Codec.nat.put v.length ++ fields (v.map P.label)

theorem permuted (s : List P.group) (g : c.group) :
    ((P.row s g).map P.action) =
      (s.map P.action).map (fun u => (act c g)⁻¹ * u * ((act c g)⁻¹)⁻¹) := by
  rw [row,List.map_map,List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply]
  change c.group.subtype (g⁻¹ * a.val * (g⁻¹)⁻¹) = _
  rw [map_mul,map_mul,map_inv,map_inv]
  rfl

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (p : ∀ i, Piece (z i))

theorem visible (h : Given p Γ) : Word Γ (fun i => (p i).answer (p i).blocks) := by
  obtain ⟨_,s,r⟩ := seed_and_orbit p h
  let k := fun i => (p i).representatives.length
  have count : Num Γ k := r.count.congr (fun _ => List.length_map _)
  have degree := h.cover.degree.liftFin k
  have entries := Atom.Probe.entries (l := fun i => (p i).representatives)
    (f := fun i => (z i).group.subtype) r h.cover.degree
  have bits := (s.liftFin k).conjugates (entries.inv degree) degree
  let f := fun i (j : Fin (k i)) => (p i).label
    ((p i).row (p i).seedList ((p i).representatives.get j))
  have each : Word (Γ.bindFin k) (fun w => f w.1 w.2) := by
    apply Word.congr bits
    intro w
    simp only [f,label,permuted]
    rfl
  apply Word.congr (count.put.append (Fields.tabulate (f := f) count each))
  intro i
  simp only [answer,blocks,List.length_map,List.map_map]
  have he : f i = ((p i).label ∘ (p i).row (p i).seedList) ∘ (p i).representatives.get := rfl
  rw [he,← List.map_ofFn,List.ofFn_get]

end Piece

end GI.LogSquared.QuotientChief
end
