module

public import GIReduce.Algebra.Finite.Transport.Frame
public import GIReduce.Algebra.Finite.Transport.Result
public import GIReduce.Position.Batches.Transversal

@[expose] public section

/-!
# Enumerating and merging the restricted transport problems

The subgroup generators are sufficient for the transversal calculation.
A branch sees a shifted target on that subgroup. The union over the
transversal is the required transporter, hence the merge only uses
generators and representatives. The work count sums the counts of all
branches, including unsuccessful ones.
-/

namespace GI.FiniteAlgebra.Dispatch

open Transport GI.Position.Batches

namespace Result

variable {G : Type*} [Group G] {S : Set G} {extra a : ℕ}
    (K : Subgroup G) (solve : ∀ w : G, Result {g : K | g.val * w ∈ S} extra a)

def collect (w : G) : Option (GeneratorCoset G) × ℕ :=
  let r := embed w (solve w)
  (r.answer,r.work)

theorem collect_correct (ws : List G) (hw : Covers K ws) :
    (⋃ z ∈ (ws.map (collect K solve)).map Prod.fst,
      (GeneratorCoset.interpret z).solutions) = S := by
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨z,hz,hg⟩
    obtain ⟨_,hu,rfl⟩ := List.mem_map.mp hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
    exact ((show g ∈ S ∩ RightSet K w from (embed w (solve w)).correct ▸ hg)).1
  · intro hg
    obtain ⟨w,hm,he⟩ := hw g
    refine ⟨_,List.mem_map_of_mem (List.mem_map_of_mem hm),?_⟩
    exact (show g ∈ answers (embed w (solve w)).answer from by
      rw [(embed w (solve w)).correct]
      exact ⟨hg,he⟩)

theorem collect_bound (ws : List G) (hn : ws ≠ []) :
    ((ws.map (collect K solve)).map Prod.snd).sum + extra ≤
      ws.length * a * (extra+1) := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    have hb : (collect K solve w).2 + extra ≤ a*(extra+1) := (solve w).bound
    by_cases he : ws = []
    · subst ws
      simpa using hb
    have hw := ih he
    rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_mul]
    omega

def gather (ws : List G) (hw : Covers K ws) (hc : TernaryClosed S) :
    Result S extra (ws.length * a) :=
  let children := ws.map (collect K solve)
  { answer := GeneratorCoset.merge (children.map Prod.fst)
    correct := by
      have he := collect_correct K solve ws hw
      exact (GeneratorCoset.merge_correct _ (he.symm ▸ hc)).trans he
    work := (children.map Prod.snd).sum
    bound := collect_bound K solve ws (by
      obtain ⟨w,hm,_⟩ := hw 1
      exact List.ne_nil_of_mem hm) }

end Result

namespace Frame

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P] (N : Frame p P)

def branch {extra a cap : ℕ} {S : Set N.G} (s : List N.G) (hi : (listGroup s).index ≤ cap)
    (hc : TernaryClosed S)
    (solve : ∀ w : N.G, Result {g : listGroup s | g.val * w ∈ S} extra a) :
    Result S extra (cap * a) :=
  let ws := transversals N.gens cap N.π N.points N.faithful N.full s
  let hw := transversals_spec N.gens cap N.π N.points N.faithful N.full s N.generated hi
  (Result.gather (listGroup s) solve ws hw.2 hc).relax (Nat.mul_le_mul_right _ hw.1)

end Frame
end GI.FiniteAlgebra.Dispatch
