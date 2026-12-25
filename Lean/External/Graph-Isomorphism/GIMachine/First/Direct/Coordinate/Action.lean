module

public import GIMachine.First.Direct.Coordinate.Index

@[expose] public section

/-!
# Assembling full permutation tables from local relabellings

A local table acts on the numbered group or on the natural letters.
The same assembly computes the image of a generator in either type
of chart. The inverse appears because the source action is a right
action, whereas the table records a homomorphism to permutations.
-/

noncomputable section

namespace GI.RAM.First.Direct.Coordinate

open Formula GI.Tables GI.Tables.Fixed.Joint GI.Tables.Label.Columns
open GI.Faithful (Perm)

section Geometry

variable {H : Type} [Group H] {d s b : ℕ} {x : Section d s H} (w : x.Seed)

abbrev Rule (b : ℕ) := (g : H) → w.moved g = w.T → Perm b

def Realizes (f : Rule w b) (ρ : RightAction x.acting (Fin (w.reps.length * b))) : Prop :=
  ∀ (g : x.acting) (y : Fin (w.reps.length * b)),
    ρ.act y g = tag (index w (column y) g.val)
      (f (normalizer w (column y) g.val) (fixes w (column y) g.val) (point y))

end Geometry

variable {α : Type} {Γ : Context α} {d s b : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] {u : ∀ i, Section (d i) (s i) (H i)}
    {w : ∀ i, (u i).Seed} {f : ∀ i, Rule (w i) (b i)}

def Readable (Γ : Context α) (f : ∀ i, Rule (w i) (b i)) : Prop :=
  ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ i z, Δ.val (r i) z = Γ.val i (e z)) →
    ∀ (g : ∀ i, H (e i)),
    Scan.Table Δ (fun i => (u (e i)).base.action (g i)) →
    ∀ h : ∀ i, (w (e i)).moved (g i) = (w (e i)).T,
      Scan.Table Δ (fun i => f (e i) (g i) (h i))

theorem Readable.liftFin (h : Readable Γ f) (m : α → ℕ) :
    Readable (Γ.bindFin m) (fun z => f z.1) := by
  intro β Δ e r hr
  exact h Δ (fun i => (e i).1) (fun j => r (some j)) (fun i z => hr (some i) z)

theorem entry (h : Given Γ u) (hs : Seeded Γ u w) (hb : Num Γ b) (hf : Readable Γ f)
    (ρ : ∀ i, RightAction (u i).acting (Fin ((w i).reps.length * b i)))
    (he : ∀ i, Realizes (w i) (f i) (ρ i))
    (g : ∀ i, (u i).acting) (hg : Scan.Table Γ (fun i => (u i).base.action (g i).val))
    (y : ∀ i, Fin ((w i).reps.length * b i)) (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => ((ρ i).act (y i) (g i)).val) := by
  let j := fun i => column (y i)
  let t := fun i => normalizer (w i) (j i) (g i).val
  obtain ⟨hj,hp⟩ := coordinates y hb hy
  obtain ⟨hk,ht⟩ := track h hs j hj (fun i => (g i).val) hg
  have q := hf Γ id id (fun _ _ => rfl) t ht (fun i => fixes (w i) (j i) (g i).val)
  have hq := q.apply (j := fun i => point (y i)) hp
  apply (tag_num (j := fun i => index (w i) (j i) (g i).val) hb hk hq).congr
  exact fun i => congrArg Fin.val (he i (g i) (y i)).symm

theorem table (h : Given Γ u) (hs : Seeded Γ u w) (hb : Num Γ b) (hf : Readable Γ f)
    (ρ : ∀ i, RightAction (u i).acting (Fin ((w i).reps.length * b i)))
    (he : ∀ i, Realizes (w i) (f i) (ρ i))
    (g : ∀ i, (u i).acting) (hg : Scan.Table Γ (fun i => (u i).base.action (g i).val)) :
    Scan.Table Γ (fun i => (ρ i).toPerm (g i)) := by
  let n := fun i => (w i).reps.length * b i
  have hi : Scan.Table Γ (fun i => (u i).base.action ((g i)⁻¹).val) :=
    Word.congr (hg.inv h.size) (fun _ => by simp only [Subgroup.coe_inv,map_inv])
  apply Scan.table (hs.count.mul hb)
  exact entry (h.liftFin n) (hs.liftFin n) (hb.liftFin n) (hf.liftFin n)
    (fun z => ρ z.1) (fun z => he z.1) (fun z => (g z.1)⁻¹) (hi.liftFin n)
    Sigma.snd (Num.finIndex Γ n)

end GI.RAM.First.Direct.Coordinate
