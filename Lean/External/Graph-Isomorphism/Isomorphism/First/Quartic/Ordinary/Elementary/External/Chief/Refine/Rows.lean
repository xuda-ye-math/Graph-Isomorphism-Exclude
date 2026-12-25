module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Coordinates

@[expose] public section

/-!
# Basis rows and conjugation matrices of the section

A handle represents its own quotient vector. Conjugating the
handle upstairs gives a representative for the transformed row
in the very same order. Zero offsets complete the affine packet.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

open scoped IsMulCommutative GI.Vector.Affine.Frame.Chief.Elementary

variable {α β : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)}
    {B : ∀ i, (M i).NormalNode}
    {e : ∀ i, Elementary (M i) (B i)}

namespace Interval

variable (h : Interval (M := M) (B := B) Γ u e)
include h

theorem width : Num Γ (fun i => (e i).coordinates.tests.length) := by
  apply h.count.congr
  intro i
  exact ((e i).suffix.size _ (e i).spans).2.symm

theorem basis :
    Word Γ (fun i => Elimination.rows (e i).coordinates.tests (e i).coordinates.gens) := by
  let n := fun i => (e i).handles.length
  have hn := h.liftFin n
  have hx := hn.handle Sigma.snd (Num.finIndex Γ n)
  apply Elimination.map_rows (l := fun i => (e i).handles) (fun i => (e i).suffix.row) h.count
  exact hn.row (fun y => ((e y.1).handles.get y.2).val) hx
    (fun y => (e y.1).suffix.row ((e y.1).handles.get y.2)) (fun _ => rfl)

theorem imageRows (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Word Γ (fun i => Elimination.rows (e i).coordinates.tests
      ((e i).handles.map fun x => (e i).action.act (g i) ((e i).suffix.row x))) := by
  let n := fun i => (e i).handles.length
  have hn := h.liftFin n
  let x := fun y : Σ i, Fin (n i) => ((e y.1).handles.get y.2).val
  let r := fun y : Σ i, Fin (n i) => (g y.1)⁻¹ * x y * g y.1
  have hx := hn.handle Sigma.snd (Num.finIndex Γ n)
  have ht := hg.liftFin n
  have hr : Scan.Table (Γ.bindFin n) (fun y => u y.1 (r y)) := by
    apply Word.congr (((ht.inv hn.degree).mul hx hn.degree).mul ht hn.degree)
    intro y
    simp only [r,x,map_mul,map_inv]
  apply Elimination.map_rows (l := fun i => (e i).handles)
    (fun i x => (e i).action.act (g i) ((e i).suffix.row x)) h.count
  refine hn.row r hr
    (fun y => (e y.1).action.act (g y.1) ((e y.1).suffix.row ((e y.1).handles.get y.2))) ?_
  intro y
  rw [(e y.1).act_val]
  simp only [r,map_mul,map_inv]
  rfl

theorem image (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Word Γ (fun i => imageWord (e i).frame (g i)) := by
  apply (h.imageRows g hg).congr
  intro i
  change _ = Elimination.rows (e i).coordinates.tests
    (((e i).handles.map (e i).suffix.row).map ((e i).action.act (g i)))
  rw [List.map_map]
  rfl

theorem generators : Num Γ (fun i => (M i).gens.length) :=
  h.ambient.count.congr (fun _ => List.length_map _)

theorem actions : Word Γ (fun i => matrices (e i).frame) := by
  let n := fun i => (M i).gens.length
  have hn := h.liftFin n
  have hg := Atom.Probe.get (l := fun y => (M y.1).gens) (f := fun y => u y.1)
    hn.ambient hn.degree (i := Sigma.snd) (Num.finIndex Γ n)
  have hw := hn.image (fun y => (M y.1).gens.get y.2) hg
  apply (h.generators.put.append (Restrict.flatMap_word (l := fun i => (M i).gens)
    (f := fun i => imageWord (e i).frame) h.generators hw)).congr
  intro i
  rw [matrices_eq]
  rfl

end Interval
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

