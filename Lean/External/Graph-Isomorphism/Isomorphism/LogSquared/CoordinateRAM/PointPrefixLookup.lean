module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixFind

@[expose] public section

/-! # Read the cache by its first hit, preserving a negative answer at that address -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

variable {G K I : α → Type} [∀ i, Group (G i)] [∀ i, Group (K i)]
    {n : α → ℕ} {U : ∀ i, (G i × K i) →* Perm (n i)}
    {F : ∀ i, ∀ p : Pair (G i × K i), p.Reply}
    {A : ∀ i, Named (G i) (I i)}
    [∀ i, DecidableEq (A i).Frame]
    (D : ∀ i, Prefix.Data (A i) (K i)) (N : α → ℕ)
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

theorem Table.seek {c : ∀ i, Prefix.Cache (A i) (K i)} (h : Table D N Γ U c)
    (x : ∀ i, (A i).Frame)
    (hx : ∀ i, x i ∈ (D i).frames) (bound : ∀ i, (A i).length (x i) ≤ N i)
    (q : ∀ i, G i → Bool)
    (hit : ∀ i, ∃ y ∈ (D i).reps (x i) none, q i y = true)
    (test : Num (Γ.bindFin fun i => (slots (A i) (D i) (N i)).length)
      (fun z => bit (let p := (slots (A z.1) (D z.1) (N z.1)).get z.2
                     p.1 = x z.1 ∧ q z.1 p.2 = true))) :
    Word Γ (fun i => Solvable.reply (U i)
      ((((D i).reps (x i) none).find? (q i)).bind (c i (x i)))) := by
  let l := fun i => slots (A i) (D i) (N i)
  let p := fun i (r : (A i).Frame × G i) => decide (r.1 = x i) && q i r.2
  have b : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit (p z.1 ((l z.1).get z.2) = true)) := by
    apply test.congr
    intro z
    simp [p,l]
  have some_hit (i : α) : ((D i).reps (x i) none).find? (q i) ≠ none := by
    obtain ⟨y,hy,t⟩ := hit i
    exact fun r => List.find?_eq_none.mp r y hy t
  choose y hy using fun i => Option.ne_none_iff_exists'.mp (some_hit i)
  have ok (i : α) : (l i).find? (p i) = some (x i,y i) := by
    exact (find_block _ (fun r => (D i).reps r none) (x i) (q i)
      (List.mem_filter.mpr ⟨hx i,decide_eq_true (bound i)⟩)).trans
        (congrArg (Option.map (fun t => (x i,t))) (hy i))
  obtain ⟨j,idx,he⟩ := find_some (l := l) (q := p) (Archive.Visible.count h) b ok
  apply (Archive.Visible.get h j idx).congr
  intro i
  rw [hy i]
  exact congrArg (fun r => Solvable.reply (U i) (c i r.1 r.2)) (he i)

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
