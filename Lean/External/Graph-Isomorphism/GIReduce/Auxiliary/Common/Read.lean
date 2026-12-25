module

public import GIReduce.Auxiliary.Common.History
public import GIReduce.Auxiliary.Common.Span

@[expose] public section

/-!
# Reading the units of a projection in the common algebra

Compute the preimage basis once and reuse it for the identity and
the generators. Each successful result gives the common unit over
the label, including its coset condition relative to the given shift.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable (C : Subalgebra F M) (d : Mˣ)

structure Reader where
  get : G → Option Mˣ
  full : ∀ g, (get g).isSome ↔ g ∈ R.history C d A
  correct : ∀ g p, get g = some p → R.Label A g p ∧ (p*d⁻¹).val ∈ C

variable [Finite (RowEnd F V)] [Finite M]

def reader (s : R.Supports A) [DecidableEq F]
    {p k m n e : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (a : Basis (Fin k) (ZMod p) F) (v : Basis (Fin n) F V)
    (b : Basis (Fin m) F A.coeff) (c : Basis (Fin e) F (R.pull C))
    [Module.Finite F R.E] : R.Reader A C d where
  get g := (Side.specified a v b c R.x (R.read d.val) g).map (fun t => R.recover C d t.2)
  full g := by
    rw [Option.isSome_map,Side.specified_iff _ _ _ _ _ _ _
      (s.cross.mono (Set.Subset.refl _) (R.pull_le C)),R.projected]
  correct g p h := by
    obtain ⟨⟨u,t⟩,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨⟨u,R.recover_eq C d _ (Side.specified_some _ _ _ _ _ _ _ ht)⟩,R.recover_mem _ _ _⟩

namespace Reader

variable {R A C d} (f : R.Reader A C d)

def batch : List G → Option (List (G × Mˣ))
  | [] => some []
  | g::l => (f.get g).bind fun p => (batch l).map (List.cons (g,p))

omit [Finite (RowEnd F V)] [Finite M] in
theorem some_iff (l : List G) :
    (f.batch l).isSome ↔ ∀ g ∈ l, g ∈ R.history C d A := by
  induction l with
  | nil => simp [batch]
  | cons g l ih =>
    rw [batch,List.forall_mem_cons,← ih,← f.full]
    cases f.get g <;> simp

omit [Finite (RowEnd F V)] [Finite M] in
theorem batch_some {l : List G} {t : List (G × Mˣ)} (h : f.batch l = some t) :
    t.map Prod.fst = l ∧ ∀ z ∈ t, R.Label A z.1 z.2 ∧ (z.2*d⁻¹).val ∈ C := by
  induction l generalizing t with
  | nil =>
    simp only [batch,Option.some.injEq] at h
    subst t
    simp
  | cons g l ih =>
    rw [batch] at h
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨he,hz⟩ := ih ht
    refine ⟨by rw [List.map_cons,he],?_⟩
    intro z h
    rcases List.mem_cons.mp h with rfl|h
    · exact f.correct _ _ hp
    · exact hz z h

end Reader

end Regular

end GI.Auxiliary.Common
