module

public import GIReduce.LogSquared.Positions.PrefixArrow

@[expose] public section

/-!
# Reassembling the local arrow cases inside a single prefix coset
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Prefix
variable {G I Q K : Type} [Group G] [Group K] [Group Q]
    (A : Named G I) (f : G →* Q)

variable (P : Check A K)

open GI.Tables.Subset Coupling

variable (D : Data A K) (N : ℕ) (hd : Correct A f P D N)
    (service : ∀ p : Pair (G × K), p.Reply)

variable {n : ℕ} {c : Cache A K}
  (hs : 0 < n → Good A f P D N (n-1) c)
  {x : A.Frame} (hx : A.length x + n ≤ N)

theorem union_map {T α : Type} [Group T] (l : List α) (a : α → Result T)
    (S : Set T) (ht : TernaryClosed S) (he : ∀ g, (∃ i ∈ l, g ∈ answers (a i)) ↔ g ∈ S) :
    answers (GeneratorCoset.merge (l.map a)) = S := by
  have hu : (⋃ b ∈ l.map a, answers b) = S := by
    ext g
    rw [Set.mem_iUnion₂,← he]
    constructor
    · rintro ⟨b,hb,hg⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      exact ⟨i,hi,hg⟩
    · rintro ⟨i,hi,hg⟩
      exact ⟨_,List.mem_map_of_mem hi,hg⟩
  exact (GeneratorCoset.merge_correct _ (hu.symm ▸ ht)).trans hu

def choices (x : A.Frame) (w : G) (i : I) :=
  (D.reps x (some i)).filter (fun u => D.member x (w⁻¹*u))

def localPlan (n : ℕ) (c : Cache A K) (x : A.Frame) (w : G) (i : I) :=
  (Query.visit (arrow A D n c x i) (choices A D x w i)).bind fun l =>
    .done (GeneratorCoset.merge l)

include hd hs hx in
theorem local_exact (hp : Law A P) (w : G) (i : I) :
    answers ((localPlan A D n c x w i).run service) = part A f P n x w i := by
  rw [localPlan,Query.run_bind,Query.visit_run,Query.run]
  apply union_map _ _ _ (part_closed A f P hp n x w i)
  intro g
  let L := locked A f x
  constructor
  · rintro ⟨u,hu,hg⟩
    obtain ⟨hr,ht⟩ := List.mem_filter.mp hu
    obtain ⟨hz,hp'⟩ := (arrow_iff A f P D N hd service hs hx i hr g).mp hg
    refine ⟨?_,hp'⟩
    simpa only [mul_assoc,mul_inv_cancel_left] using
      L.mul_mem ((hd.member _ _).mp ht) hz.1
  · rintro ⟨hg,hp'⟩
    obtain ⟨u,hu,ht⟩ := hd.cover x (by omega) (some i) g.1
    refine ⟨u,List.mem_filter.mpr ⟨hu,(hd.member _ _).mpr ?_⟩,
      (arrow_iff A f P D N hd service hs hx i hu g).mpr ⟨ht,hp'⟩⟩
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
      L.mul_mem hg (L.inv_mem ht.1)

end Prefix

end Mixed
end GI.LogSquared.Positions
end

