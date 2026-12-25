module

public import GIMachine.First.Direct.Access
public import GIMachine.First.Affine.Chart.Transport
public import GIMachine.First.Affine.Chart.Orbit.Index
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Finding the moving factor and its normalizing element

A table entry needs the ordered index of the image factor and the
normalizer obtained by going out to the chosen source factor, acting
and returning from the chosen target factor. The auxiliary index is
unique by distinctness of the orbit representatives.
-/

noncomputable section

namespace GI.RAM.First.Direct

open Formula GI.Tables GI.Tables.Fixed.Joint GI.Tables.Label.Columns

namespace Coordinate

section Geometry

variable {H : Type} [Group H] {d s : ℕ} {x : Section d s H}
    (w : x.Seed) (j : w.Index) (g : H)

theorem exists_index : ∃ k : w.Index, w.moved (w.pos k) = w.moved (w.pos j * g) := by
  obtain ⟨r,hr,h⟩ := w.covers.2 (w.pos j * g)
  obtain ⟨k,rfl⟩ := List.get_of_mem hr
  exact ⟨k,h⟩

def index : w.Index := (exists_index w j g).choose

theorem located : w.moved (w.pos (index w j g)) = w.moved (w.pos j * g) :=
  (exists_index w j g).choose_spec

def normalizer := w.pos j * g * (w.pos (index w j g))⁻¹

theorem fixes : w.moved (normalizer w j g) = w.T :=
  Affine.Chart.Transport.fixes w _ _ _ (located w j g)

end Geometry

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] {u : ∀ i, Section (d i) (s i) (H i)}
    {w : ∀ i, (u i).Seed} {n b : α → ℕ}

theorem position (h : Given Γ u) (hs : Seeded Γ u w)
    (j : ∀ i, (w i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (u i).base.action ((w i).pos (j i))) :=
  Atom.Probe.get (l := fun i => (w i).reps) (f := fun i => (u i).base.action)
    hs.reps h.size (i := j) hj

theorem track (h : Given Γ u) (hs : Seeded Γ u w)
    (j : ∀ i, (w i).Index) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, H i) (hg : Scan.Table Γ (fun i => (u i).base.action (g i))) :
    Num Γ (fun i => (index (w i) (j i) (g i)).val) ∧
    Scan.Table Γ (fun i => (u i).base.action (normalizer (w i) (j i) (g i))) := by
  have step : Scan.Table Γ (fun i => (u i).base.action ((w i).pos (j i) * g i)) :=
    Word.congr ((position h hs j hj).mul hg h.size) (fun _ => by simp only [map_mul])
  let k := fun i => index (w i) (j i) (g i)
  have hk := Affine.Chart.Orbit.sectionIndex u w h.size hs.marker hs.root hs.reps
    (fun i => (w i).pos (j i) * g i) step k (fun _ => located _ _ _)
  refine ⟨hk,?_⟩
  apply Word.congr (step.mul ((position h hs k hk).inv h.size) h.size)
  intro i
  simp only [normalizer,map_mul,map_inv,k]

theorem tag_num {j : ∀ i, Fin (n i)} {k : ∀ i, Fin (b i)} (hb : Num Γ b)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => (tag (j i) (k i)).val) := hk.add (hb.mul hj)

theorem coordinates (y : ∀ i, Fin (n i * b i)) (hb : Num Γ b)
    (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => (column (y i)).val) ∧ Num Γ (fun i => (point (y i)).val) := by
  have left := Atom.Prime.divide hy hb
  exact ⟨left,(hy.sub (hb.mul left)).congr (fun i => by
    change (y i).val - b i * ((y i).val / b i) = (y i).val % b i
    have eq := Nat.mod_add_div (y i).val (b i)
    omega)⟩

end Coordinate

end GI.RAM.First.Direct
