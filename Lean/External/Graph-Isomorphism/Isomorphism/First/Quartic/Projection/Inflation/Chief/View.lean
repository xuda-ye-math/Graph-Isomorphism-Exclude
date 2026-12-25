module

public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Action
public import GIMachine.First.Affine.Chart.Seed.Result
public import GIMachine.First.Affine.Chart.Orbit.Result

@[expose] public section

/-!
# Reading the factor, its order and the list of its conjugates

The visible input consists solely of permutation tables and a bound
on the order. All orbit representatives retain their original order.
-/

namespace GI.RAM.QuarticProjection.Inflation.Chief

open GI.Tables.Fixed Formula First First.Affine.Chart First.Image

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {x : ∀ i, Joint.Section (d i) (s i) (G i)}

structure View (Γ : Context α) (x : ∀ i, Joint.Section (d i) (s i) (G i)) : Prop where
  size : Num Γ s
  lower : PermList Γ (fun i => (x i).factor.lower.map (x i).base.action)
  marker : Scan.Table Γ (fun i => (x i).upperBase.action (x i).seed.g)
  roots : PermList Γ (fun i => (x i).seed.gens.map (x i).upperBase.action)
  reps : PermList Γ (fun i => (x i).seed.reps.map (x i).base.action)
  order : Num Γ (fun i => (x i).seed.order)

namespace View

theorem read (x : ∀ i, Joint.Section (d i) (s i) (G i))
    (hn : Num Γ s) (hl : PermList Γ (fun i => (x i).factor.lower.map (x i).base.action))
    (hu : PermList Γ (fun i => (x i).factor.upper.map (x i).base.action))
    (ha : PermList Γ (fun i => (x i).base.gens.map (x i).base.action))
    {cap : α → ℕ} (hc : Num Γ cap) (hm : ∀ i, (x i).seed.order ≤ cap i) :
    View Γ x := by
  obtain ⟨h,r⟩ := Seed.sectionSeed x hn hl hu
  exact ⟨hn, hl, h, r, Orbit.sectionReps x (fun i => (x i).seed) hn h r ha,
    Seed.sectionOrder x (fun i => (x i).seed) hn (Seed.relations x hl) r hc hm⟩

theorem pull {β : Type} {Δ : Context β} (h : View Γ x)
    (e : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    View Δ (fun z => x (e z)) :=
  ⟨h.size.pull e r hr, Word.pull h.lower e r hr, Word.pull h.marker e r hr,
    Word.pull h.roots e r hr, Word.pull h.reps e r hr, h.order.pull e r hr⟩

theorem liftFin (h : View Γ x) (n : α → ℕ) : View (Γ.bindFin n) (fun z => x z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem count (h : View Γ x) : Num Γ (fun i => degree (x i)) :=
  (h.reps.count.congr (fun _ => List.length_map _)).mul h.order

theorem pos (h : View Γ x) (j : ∀ i, (x i).seed.Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (x i).base.action ((x i).seed.pos (j i))) := by
  let k := fun i => (j i).cast (List.length_map (f := (x i).base.action)).symm
  apply Word.congr (h.reps.get h.size (i := k) hj)
  intro i
  simp [k]

theorem route (h : View Γ x) (g : ∀ i, G i)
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

end View
end GI.RAM.QuarticProjection.Inflation.Chief
