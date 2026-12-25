module

public import GIReduce.LogSquared.Explicit.Program
public import GIMachine.Execution

@[expose] public section

/-! # Reading a GI transport answer on the original cover -/

namespace GIE.Backend

open GI GI.LogSquared.Explicit

variable {v t a b : ℕ} {c : Cover (Fin v)} {p : RAM.Program}

/-- A decoded reply, including its literal bit execution. The coset lives on the
cover. A successful quotient comparison alone would lose the denominator. -/
def Call (p : RAM.Program) (a b t : ℕ) (q : Request c) (r : Reply c) : Prop :=
  Complete c q.solutions r ∧
  ∃ k final, RAM.run (LogSquaredBudget a b (size t c q) t)
      ⟨[p],RAM.State.initial (input t c q)⟩ = some (k,final) ∧
    (input t c q).length + k + (final.reg 1).length ≤ LogSquaredBudget a b (size t c q) t ∧
    (Faithful.Payload.cosetCodec v).option.decode (final.reg 1) = some (ambient c r)

theorem call_iff {q : Request c} {r : Reply c} :
    Call p a b t q r ↔ Complete c q.solutions r ∧
      RAM.RunsIn p (input t c q) (output c r) (LogSquaredBudget a b (size t c q) t) := by
  constructor
  · rintro ⟨h,k,s,run,le,decode⟩
    have out := (output_exact c r _).mp decode
    exact ⟨h,k,s,RAM.halts_of_run _ run,out,by rwa [← out]⟩
  · rintro ⟨h,k,s,runs,out,le⟩
    rw [← out] at le
    exact ⟨h,k,s,runs.run_eq _ (by omega),le,(output_exact c r _).mpr out⟩

theorem request (program : Bound p a b) (q : Request c)
    (ht : 5 ≤ t) (hc : GammaHat t c.denote) :
    ∃ r : Reply c, Call p a b t q r := by
  obtain ⟨r,hz⟩ := program t v c q ht hc
  exact ⟨r,call_iff.mpr hz⟩

theorem price {q : Request c} {r : Reply c} (h : Call p a b t q r) {N : ℕ}
    (base : 16 ≤ N) (group : t ≤ N) (cover : v ≤ N)
    (rows : q.rows ≤ N) (word : (input t c q).length ≤ N) :
    RAM.RunsIn p (input t c q) (output c r) (LogSquaredBudget a b N t) := by
  obtain ⟨_,k,s,runs,out,le⟩ := call_iff.mp h
  have hs : size t c q ≤ N := max_le base (max_le group (max_le cover (max_le rows word)))
  exact ⟨k,s,runs,out,le.trans (LogSquaredBudget.mono hs le_rfl)⟩

/-- The wire stores the inverse of the forward movement on row indices. -/
theorem wire_orientation {G X : Type*} [Group G] (ρ : RightAction G X) (g h : G) (x : X) :
    ρ.toPerm (g*h) (ρ.act (ρ.act x g) h) = x ∧
    ρ.actEquiv (g*h) = ρ.actEquiv h * ρ.actEquiv g := by
  rw [← ρ.act_mul]
  exact ⟨ρ.act_inv x (g*h),ρ.actEquiv_mul g h⟩

theorem small_cover (c : Cover (Fin v)) (hle : v ≤ t) : GammaHat t c.denote :=
  GammaHat.of_surjective c.project c.project_surjective
    ((GammaHat.perm (by simpa using hle : Fintype.card (Fin v) ≤ t)).subgroup c.group)

end GIE.Backend
