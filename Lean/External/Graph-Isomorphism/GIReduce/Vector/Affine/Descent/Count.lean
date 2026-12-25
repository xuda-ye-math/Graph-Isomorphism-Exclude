module

public import GIReduce.Vector.Affine.Descent.Loop

@[expose] public section

/-!
# Bounds for the actual quotient recursion tree

A failed first child can stop the execution before a second child
is formed. Its dimension deficit pays for the one-child node. This
gives the same bound as in the full binary tree.
-/

namespace GI.Vector.Affine.Procedures

variable {p d k s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (D : Procedures d k)

structure Budget (D : Procedures d k) (s B : ℕ) : Prop where
  select {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (h : N.Envelope k s) (hn : 0 < N.dimension) :
    (D.select N h hn).2 ≤ B
  simple {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (x : Job N) (h : N.Envelope k s)
    (hn : 0 < N.dimension) (hs : N.action.Simple) : (D.simple x h hn hs).2 ≤ B

def Within (x : Job N) (u : Execution x) (s : ℕ) : Prop :=
  u.nodes + 1 ≤ 2*N.dimension ∧ u.leaves ≤ u.dimensions ∧ u.dimensions ≤ N.dimension ∧
  ∀ B, D.Budget s B → u.charge ≤ (u.nodes + u.leaves)*B

theorem run_within (x : Job N) (h : N.Envelope k s) (hn : 0 < N.dimension) :
    D.Within x (D.run x h hn) s := by
  induction N,x,h,hn using exportedRunInduct (p := p) (P := P) (s := s) D with
  | case1 N x h hn z hi he =>
    unfold z at he
    rw [run,he]
    refine ⟨show 1+1 ≤ 2*N.dimension by omega,hn,le_rfl,?_⟩
    intro B hb
    exact (Nat.add_le_add (hb.select N h hn) (hb.simple x h hn hi.down)).trans_eq
      (two_mul B).symm
  | case2 N x h hn z C he u hu _ ih =>
    unfold z at he
    rw [run,he]
    simp only
    split
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
      change u.nodes + 1 ≤ 2*C.upper.dimension at h₁
      have he' := C.upper_lt
      refine ⟨show 1+u.nodes+1 ≤ 2*N.dimension by omega,h₂,h₃.trans he'.le,?_⟩
      intro B hb
      refine (Nat.add_le_add (hb.select N h hn) (h₄ B hb)).trans_eq ?_
      show B + (u.nodes + u.leaves)*B = (1 + u.nodes + u.leaves)*B
      rw [Nat.add_assoc 1,Nat.add_mul 1,one_mul]
    · rename_i hh
      cases hu.symm.trans hh
  | case3 N x h hn z C he u b hu hb ihu ihl =>
    unfold z at he
    rw [run,he]
    simp only
    split
    · rename_i hh
      cases hu.symm.trans hh
    · rename_i b' hb'
      cases Option.some.inj (hu.symm.trans hb')
      let l := D.run (x.residual C b hb) (h.lower C b.generators (u.reply.short b hu)) C.lower_pos
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ihu
      obtain ⟨g₁,g₂,g₃,g₄⟩ := ihl
      change u.nodes + 1 ≤ 2*C.upper.dimension at h₁
      change u.dimensions ≤ C.upper.dimension at h₃
      have hl : l.nodes + 1 ≤ 2*C.lower.dimension := g₁
      have hd : l.dimensions ≤ C.lower.dimension := g₃
      have hs := C.sum_eq
      refine ⟨show 1+u.nodes+l.nodes+1 ≤ 2*N.dimension by omega,Nat.add_le_add h₂ g₂,
        show u.dimensions + l.dimensions ≤ N.dimension by omega,?_⟩
      intro B hB
      refine (Nat.add_le_add (Nat.add_le_add (hB.select N h hn) (h₄ B hB)) (g₄ B hB)).trans_eq ?_
      show B + (u.nodes + u.leaves)*B + (l.nodes+l.leaves)*B =
        (1 + u.nodes + l.nodes + (u.leaves+l.leaves))*B
      simp only [Nat.add_mul,one_mul]
      omega

end GI.Vector.Affine.Procedures
