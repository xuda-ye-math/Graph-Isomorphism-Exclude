module

public import GIReduce.Bound.Ordinary.TopPrincipal.Request
public import GIReduce.Vector.Affine.Principal.Restore

@[expose] public section

/-!
# A coordinate table for pure fourth powers

Readings need only preserve equality when moved between labels.
Simultaneous equality separates annihilators. Thus the resulting
matches need not include all projective transporters.
-/

namespace GI.Vector.Affine.Frame.Coordinate

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

structure Chart (N : Frame.{0,0} p P d) where
  count : ℕ
  small : count ≤ N.dimension^132
  labels : RightAction N.G (Fin count)
  W : Fin count → Type
  read : ∀ i, N.V → W i
  transport : ∀ (i) (g : N.G) (v u : N.V), read i v = read i u →
    read (labels.act i g) (N.action.act g v) = read (labels.act i g) (N.action.act g u)
  separate : ∀ v u, (∀ i, read i v = read i u) →
    N.action.annihilator v = N.action.annihilator u

namespace Chart

variable (C : Chart N) (x : N.VectorPair)

def entries : Table N.G (Fin C.count) :=
  fun i j => {g | C.labels.act i g = j ∧
    C.read j (N.action.act g x.source) = C.read j x.target}

theorem compatible : Compatible C.labels (C.entries x) where
  moves _ _ _ h := h.1
  ternary := by
    intro i i' j j' g h k hg hh hk
    refine ⟨C.labels.act_ternary hg.1 hh.1 hk.1,?_⟩
    have h₁ := C.transport j (h⁻¹ * k) _ _ (hg.2.trans hh.2.symm)
    rw [C.labels.act_mul,(C.labels.act_eq_iff _ _ _).mp hh.1,hk.1,
      ← N.action.act_mul,← N.action.act_mul,← mul_assoc,← mul_assoc,
      mul_inv_cancel,one_mul] at h₁
    exact h₁.trans hk.2

theorem includes : x.solutions ⊆ Matches C.labels (C.entries x) :=
  fun _ h _ => ⟨rfl,congrArg _ h⟩

theorem projective :
    Matches C.labels (C.entries x) ⊆ N.projectiveSet x.source x.target := by
  intro g hg
  apply (N.projective_mem _ _ g).mpr
  apply C.separate
  intro i
  have h := (hg (C.labels.act i g⁻¹)).2
  rw [C.labels.inv_act] at h
  exact h

end Chart
end GI.Vector.Affine.Frame.Coordinate
