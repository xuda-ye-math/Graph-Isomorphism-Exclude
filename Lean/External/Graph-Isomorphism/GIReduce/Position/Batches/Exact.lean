module

public import GIReduce.Position.Batches.Question

@[expose] public section

/-!
# Exact transport after a relaxed coset

For a selected solvable subgroup, compute the transversal, issue the
linear requests, reattach the normal generators and right tails, then
merge. Compression precedes projection out of the faithful permutation
domain. The result is precisely the intersection of the relaxed coset
with the exact transporter.
-/

noncomputable section

namespace GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

variable {S G F V P : Type*} [Group S] [Group G] [Field F] [AddCommGroup V] [Module F V]
    [Fintype P] [DecidableEq P] [DecidableEq S]
    (σ : RightAction S P) (ps : List P) (hσ : Function.Injective σ.toPerm) (hp : ∀ p, p ∈ ps)

def retain (a : Option (GeneratorCoset S)) : Option (GeneratorCoset S) :=
  a.map fun b => ⟨compressWith (Sift.fastMember σ ps) b.generators,b.rep⟩

include hσ hp in
theorem retain_correct (a : Option (GeneratorCoset S)) :
    answers (retain σ ps a) = answers a := by
  cases a with
  | none => rfl
  | some b =>
    change RightSet (listGroup (compressWith (Sift.fastMember σ ps) b.generators)) b.rep =
      RightSet (listGroup b.generators) b.rep
    rw [(Sift.fastCompress_correct _ hσ _ hp _).1]

include hσ hp in
theorem finish_length (p : S →* G) (z : G) (a : Option (GeneratorCoset S))
    {c : GeneratorCoset G} (hc : finish p z (retain σ ps a) = some c) :
    c.generators.length ≤ Nat.card P * Nat.card P := by
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp hb
  simpa only [List.length_map] using (Sift.fastCompress_correct _ hσ _ hp x.generators).2

namespace Selection

variable {K : Subgroup S} {cap size : ℕ} (C : Selection K cap size)
    (ρ : ProjectiveRight F G V) {n : ℕ} (b : Basis (Fin n) F V)
    (rs ts : List V) (p : S →* G) (z : G) (s ks : List S)

def plan : Query
    (LinearQuestion.Reply (F := F) (H := C.T) (V := End F V) (P := P))
    (Option (GeneratorCoset G)) :=
  let l := C.reps σ ps hσ hp s ks
  (C.trials σ ps hσ hp ρ b rs ts p z ks l).bind fun ys =>
    .done (finish p z (retain σ ps (GeneratorCoset.merge ys)))

variable (service : ∀ q : LinearQuestion F C.T (End F V) P, q.Reply)

theorem plan_run :
    (C.plan σ ps hσ hp ρ b rs ts p z s ks).run service =
      finish p z (retain σ ps
        (restore ks C.T (C.reps σ ps hσ hp s ks)
          (fun r => (service (C.question σ ps hσ hp ρ b rs ts p z r)).answer))) := by
  rw [plan, Query.run_bind, trials_run, Query.run]
  rfl

theorem plan_length {c : GeneratorCoset G}
    (hc : (C.plan σ ps hσ hp ρ b rs ts p z s ks).run service = some c) :
    c.generators.length ≤ Nat.card P * Nat.card P := by
  rw [plan_run] at hc
  exact finish_length σ ps hσ hp p z _ hc

theorem plan_requests :
    (C.plan σ ps hσ hp ρ b rs ts p z s ks).requests service =
      (C.reps σ ps hσ hp s ks).map (C.question σ ps hσ hp ρ b rs ts p z) := by
  rw [plan, Query.requests_bind, Query.requests, List.append_nil, trials_requests]

theorem plan_count (hs : listGroup s = ⊤) (hk : listGroup ks = K) :
    ((C.plan σ ps hσ hp ρ b rs ts p z s ks).requests service).length ≤ cap := by
  rw [plan_requests, List.length_map]
  exact (C.reps_spec σ ps hσ hp s ks hs hk).1

theorem plan_correct [K.Normal] (hs : listGroup s = ⊤) (hk : listGroup ks = K)
    (hfix : K ≤ (ρ.subspaces.comap p).stabilizer (rowSpan F rs)) :
    answers ((C.plan σ ps hσ hp ρ b rs ts p z s ks).run service) =
      RightSet p.range z ∩ {g | ρ.subspaces.act (rowSpan F rs) g = rowSpan F ts} := by
  rw [plan_run]
  apply finish_correct
  rw [retain_correct σ ps hσ hp]
  refine restore_correct _ _ _ K C.T _ _ _ hk hfix
    (C.reps_spec σ ps hσ hp s ks hs hk).2 ?_
  intro r _
  exact (service _).correct.trans (C.question_exact σ ps hσ hp ρ b rs ts p z r)

end Selection

end GI.Position.Batches
