module

public import Isomorphism.First.Quartic.Projection.Inflation.Chief.View
public import GIMachine.First.Affine.Chart.Seed.Order

@[expose] public section

/-!
# Recovering a section before computing its order

The conjugate representatives are obtained by an orbit search.
Moving a representative and producing its normalizer element
uses no enumeration of a simple factor.
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Chief

open GI.RAM.QuarticProjection.Inflation.Chief (normalizer dest moved)
open GI.Tables.Fixed Formula First First.Affine.Chart First.Image

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {x : ∀ i, Joint.Section (d i) (s i) (G i)}

structure SectionData (Γ : Context α) (x : ∀ i, Joint.Section (d i) (s i) (G i)) : Prop where
  size : Num Γ s
  lower : PermList Γ (fun i => (x i).factor.lower.map (x i).base.action)
  marker : Scan.Table Γ (fun i => (x i).upperBase.action (x i).seed.g)
  roots : PermList Γ (fun i => (x i).seed.gens.map (x i).upperBase.action)
  reps : PermList Γ (fun i => (x i).seed.reps.map (x i).base.action)

namespace SectionData

theorem read (x : ∀ i, Joint.Section (d i) (s i) (G i))
    (hn : Num Γ s) (hl : PermList Γ (fun i => (x i).factor.lower.map (x i).base.action))
    (hu : PermList Γ (fun i => (x i).factor.upper.map (x i).base.action))
    (ha : PermList Γ (fun i => (x i).base.gens.map (x i).base.action)) :
    SectionData Γ x := by
  obtain ⟨h,r⟩ := Seed.sectionSeed x hn hl hu
  exact ⟨hn, hl, h, r, Orbit.sectionReps x (fun i => (x i).seed) hn h r ha⟩

theorem pull {β : Type} {Δ : Context β} (h : SectionData Γ x)
    (e : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    SectionData Δ (fun z => x (e z)) :=
  ⟨h.size.pull e r hr, Word.pull h.lower e r hr, Word.pull h.marker e r hr,
    Word.pull h.roots e r hr, Word.pull h.reps e r hr⟩

theorem liftFin (h : SectionData Γ x) (n : α → ℕ) : SectionData (Γ.bindFin n) (fun z => x z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem pos (h : SectionData Γ x) (j : ∀ i, (x i).seed.Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (x i).base.action ((x i).seed.pos (j i))) := by
  let k := fun i => (j i).cast (List.length_map (f := (x i).base.action)).symm
  apply Word.congr (h.reps.get h.size (i := k) hj)
  intro i
  simp [k]

theorem route (h : SectionData Γ x) (g : ∀ i, G i)
    (hg : Scan.Table Γ (fun i => (x i).base.action (g i)))
    (j : ∀ i, (x i).seed.Index) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (dest (x i) (j i) (g i)).val) ∧
      Scan.Table Γ (fun i => (x i).base.action (normalizer (x i) (j i) (g i))) := by
  have hv : Scan.Table Γ (fun i => (x i).base.action ((x i).seed.pos (j i) * g i)) := by
    apply Word.congr ((h.pos j hj).mul hg h.size)
    intro i
    simp only [map_mul]
  have hd := Orbit.sectionIndex x (fun i => (x i).seed) h.size h.marker h.roots h.reps
    (fun i => (x i).seed.pos (j i) * g i) hv
    (fun i => dest (x i) (j i) (g i)) (fun i => moved (x i) (j i) (g i))
  refine ⟨hd,?_⟩
  apply Word.congr (hv.mul ((h.pos _ hd).inv h.size) h.size)
  intro i
  simp only [normalizer,map_mul,map_inv]

end SectionData
end GI.RAM.QuarticProjection.SingleExponential.Chief
