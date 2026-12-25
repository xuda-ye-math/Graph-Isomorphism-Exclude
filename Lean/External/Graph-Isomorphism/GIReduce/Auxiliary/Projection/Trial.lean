module

public import GIReduce.Auxiliary.Projection.Batch

@[expose] public section

/-!
# One projected transporter

Test the identity and the supplied generators against the same target.
Success records the shift and normalized lifts. Failure is a proper
projected problem on the original vector space.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

namespace Stage

variable [Finite (RowEnd F V)]
  (S : Stage A.operators B.operators x) (y : V) (l : List G)

structure Passes where
  unit : A.coeffˣ
  identity : S.Pass y (A.matrix (1,unit))
  lifts : A.Lifts S.newU
  ordered : lifts.pairs.map A.label = l

inductive Trial
  | proper (missing : A.question S.E x y ≠ Set.univ)
  | pass (result : S.Passes y l)

variable {S y l}

def normalizeLifts (u : A.coeffˣ) (hu : S.Pass y (A.matrix (1,u))) (t : List A.Pair)
    (ht : t.map A.label = l) (ok : ∀ r ∈ t, S.Pass y (A.matrix r)) (hl : listGroup l = ⊤) :
    S.Passes y l := by
  let v := t.map (fun r => r * (1,u)⁻¹)
  have hv : v.map A.label = l := by
    rw [← ht,List.map_map]
    exact List.map_congr_left fun r _ => by simp [Side.label]
  refine ⟨u,hu,⟨v,?_,by rw [hv,hl]⟩,hv⟩
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact hu.lift (ok s hs)

section Run

variable {p k m n r : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  [DecidableEq F] (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F V)
  (a : Basis (Fin m) F A.coeff)
  {S : Stage A.operators B.operators x} (e : Basis (Fin r) F S.E)
  (y : V)

def trial (l : List G) (hl : listGroup l = ⊤) : S.Trial y l := by
  match hu : Side.firstUnit d b A a e x y 1 with
  | none =>
    apply Trial.proper
    intro h
    have hh := (Side.firstUnit_iff d b a e x y 1 (S.cross.right _)).mpr (h.symm ▸ Set.mem_univ _)
    simp [hu] at hh
  | some u =>
    match ht : batch d b a e y l with
    | none =>
      apply Trial.proper
      intro h
      have hh := (batch_iff d b a e y l).mpr (fun g _ => h.symm ▸ Set.mem_univ g)
      simp [ht] at hh
    | some t =>
      have hh := batch_some d b a e y ht
      exact .pass (normalizeLifts u (Side.firstUnit_some d b a e x y 1 (S.cross.right _) hu)
        t hh.1 hh.2 hl)

end Run
end Stage

end GI.Auxiliary.Projection
