module

public import Isomorphism.First.Alternative.Ordinary.Blocks
public import Isomorphism.First.Alternative.Ordinary.Substitute

@[expose] public section

/-!
# Uniform two-pass code

Only the internal presentations actually emitted by the first block
are expanded. Their degrees, their second-pass work and the saved
words are bounded independently, before taking the polynomial bound
for the substituted source program.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.RAM GI.Faithful Candidate Candidate.Source

theorem substitution_price {m n A p B q N : ℕ} (pos : 0 < N)
    (hn : n ≤ A*N^p) (hm : m ≤ n*(B*(3*N+n)^q+1)) :
    m ≤ A*(B*(3+A)^q+1)*N^(p+max 1 p*q) := by
  have h₀ : N ≤ N^max 1 p :=
    Nat.le_self_pow (by omega) _
  have h₁ : n ≤ A*N^max 1 p :=
    hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right _ _)))
  have h₂ : 3*N+n ≤ (3+A)*N^max 1 p := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left 3 h₀) h₁
  have h₃ := Nat.mul_le_mul_left B (Nat.pow_le_pow_left h₂ q)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc] at h₃
  have h₄ : B*(3*N+n)^q+1 ≤ (B*(3+A)^q+1)*N^(max 1 p*q) := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add h₃ (Nat.one_le_pow _ _ pos)
  rw [Nat.pow_add,Nat.mul_mul_mul_comm]
  exact hm.trans (Nat.mul_le_mul hn h₄)

variable {k d : ℕ} {B : Family} (F : FirstBlock k B) (S : SecondBlock k B)

def pairCode (p q : Block) := p.substitute (SecondBlock.expand q)

def combine : Continuation k B where
  code := pairCode F.code S.code
  A := F.A*(S.factor*(3+F.A)^S.power+1)
  b := F.b+max 1 F.b*S.power
  run := by
    intro d hd x hs hp g hg
    let t := B.pick.choose hd x hs
    let f := B.responses hd x g
    let q := B.inner hd t hs.le
    let N := x.degree+2+d+q.localCost g
    have hF := B.first_cost hd t hs.le g
    obtain ⟨n,run,hn⟩ := F.run d hd x hs hp f (B.answer_good hd g hg)
    have hi : n ≤ F.A*N^F.b :=
      hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hF _) _))
    let log := fun j => ((B.strategy.services d hd).passes.second x j).requests g
    have resolve : ∀ j ∈ (B.firstBody hd t hs.le).requests f, ∀ w : Bits,
        w.length ≤ ((live x.degree (FrameTable.Promotion.output t) (witness k d)).reg
          (buffer k).saved).length+n →
        ∃ m, Eval (channel k x g) (SecondBlock.expand S.code)
          ((firstChannel k B x f).before j w) ((firstChannel k B x f).after j w) (log j) m ∧
          m ≤ S.factor*(3*N+n)^S.power := by
      intro j hj w hw
      rw [live_spare,List.length_nil,Nat.zero_add] at hw
      obtain ⟨hc,hJ⟩ := B.first_size hd t hs.le f j hj
      have hdg : j.val.degree+2 ≤ q.localCost g := hJ.trans hF
      have hcost : ((B.strategy.services d hd).passes.second x j).localCost g ≤
          q.localCost g := B.second_cost hd t hs.le g j hj
      obtain ⟨m,r,hm⟩ := S.expanded hd x j hc g hg w
      exact ⟨m,r,hm.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by unfold N; omega) _))⟩
    obtain ⟨m,r,hm⟩ := run.substitute (D := channel k x g) rfl (witness k d) log resolve
    dsimp only
    rw [Family.inner,Query.run_substitute,Query.requests_substitute]
    exact ⟨m,r,substitution_price (by omega) hi hm⟩

end GI.Graph.FirstPlans.Alternative.Promoted
