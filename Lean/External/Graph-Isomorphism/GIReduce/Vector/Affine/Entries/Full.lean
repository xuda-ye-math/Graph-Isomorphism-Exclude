module

public import GIReduce.Vector.Affine.Entries.Parity

@[expose] public section

/-!
# Combining even and odd answers in the natural permutation image

Each branch solves a single line transporter in the alternating group,
with its target moved back by the chosen representative. The union
is ternary closed and yields the complete coset of local images.
-/

noncomputable section

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Equiv Tables.Label.Decode
variable {w} [DecidableEq P] {i : w.Index}

theorem Chart.closed (C : w.Chart i) (v u : w.system.Component i) :
    TernaryClosed (C.fiber v u) := by
  rintro _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
  exact ⟨a*b⁻¹*c,(w.localAction i).act_ternary ha hb hc,by rw [map_mul,map_mul,map_inv]⟩

namespace Natural

variable (t : w.Natural i) (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
  (v u : w.system.Component i)

def branch (r : w.labels.stabilizer i) : Option (GeneratorCoset (Perm (Fin t.n))) :=
  Dispatch.Result.shift (Alt t.n).subtype ((t.chart hs hn).map r)
    (t.runEven hs hn v ((w.localAction i).act u r⁻¹))

theorem branch_iff (r : w.labels.stabilizer i) (a : Perm (Fin t.n)) :
    a ∈ answers (t.branch hs hn v u r) ↔
      ∃ g : Alt t.n, (w.localAction i).act v (t.liftEven hs hn g * r) = u ∧
        (t.chart hs hn).map (t.liftEven hs hn g * r) = a := by
  erw [branch,Dispatch.Result.shift_exact,(t.even_exact _ _ _ _).1]
  refine exists_congr fun g => ?_
  rw [map_mul,t.even_image,(w.localAction i).act_mul, (w.localAction i).act_eq_iff]
  exact and_congr eq_comm Iff.rfl

def branches := (t.slices hs hn).map (t.branch hs hn v u)

theorem union :
    (⋃ b ∈ t.branches hs hn v u, answers b) = (t.chart hs hn).fiber v u := by
  ext a
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨b,hb,ha⟩
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨g,hg,he⟩ := (t.branch_iff _ _ _ _ _ _).mp ha
    exact ⟨_,hg,he⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨r,hr,b,hb⟩ := t.decomposition hs hn g
    refine ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,(t.branch_iff _ _ _ _ _ _).mpr ?_⟩
    exact ⟨b,((t.chart hs hn).same v hb).trans hg,hb⟩

def solve : (t.chart hs hn).Reply v u :=
  (t.chart hs hn).finish v u (GeneratorCoset.merge (t.branches hs hn v u))
    ((GeneratorCoset.merge_correct _ (show TernaryClosed (⋃ b ∈ t.branches hs hn v u,
      answers b) from by rw [t.union]; exact Chart.closed _ _ _)).trans (t.union hs hn v u))

def requests : ℕ :=
  ((t.slices hs hn).map fun r => t.countEven hs hn v ((w.localAction i).act u r⁻¹)).sum

theorem requests_bound : t.requests hs hn v u ≤ 2 * letterCap t.n := by
  apply le_trans _ (Nat.mul_le_mul_right _ (t.slices_length hs hn))
  unfold requests
  generalize t.slices hs hn = l
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (t.even_exact _ _ _ _).2.2

end Natural
end GI.Vector.Affine.Job.Seed
