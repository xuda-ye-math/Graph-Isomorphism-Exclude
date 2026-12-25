module

public import GIReduce.Vector.Affine.Search.Visible

@[expose] public section

/-!
# A nonprincipal affine action without a linear-kernel oracle

Grow a known silent denominator. Every silent step doubles its
order. A visible abelian step gives all translations. Otherwise
the returned perfect chief section acts faithfully on the module.
The proof retains its lifted simple subnormal seed.
-/

set_option backward.proofsInPublic true
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
namespace GI.Vector.Affine.Job

open GI.FiniteAlgebra GI.Service Search ChiefStep Subgroup

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} (x : Job N)

structure Seed where
  lower : Node N.G (Fintype.card P)
  upper : Node N.G (Fintype.card P)
  silent : Silent N.action x.f lower.group
  active : ¬ Kills N.action upper.group
  chief : ChiefStep lower.group upper.group
  perfect : Group.IsPerfect (sectionGroup lower.group upper.group)
  seed : N.G
  inside : seed ∈ upper.group
  atom : SimpleAt (QuotientGroup.mk' lower.group seed)

structure SearchResult (k : ℕ) where
  out : x.Reply ⊕ x.Seed
  rounds : ℕ
  steps : ℕ
  length : rounds ≤ k
  bound : steps ≤ rounds * (Fintype.card P ^ 2 + 1)

variable [DecidableEq P] (hi : N.action.Simple) (hn : ¬ Principal N.action x.f)

def stop (B : Node N.G (Fintype.card P)) (hb : Silent N.action x.f B.group)
    (U : B.Head) (g : N.G) (hg : x.visible U.upper = some g) :
    x.Reply ⊕ x.Seed := by
  if he : N.linearTest U.upper.gens then
    have h := (N.linearTest_iff _).mp he
    rw [U.upper.generated] at h
    have t := x.visible_some _ hg
    exact .inl (x.byTranslations U.upper.group U.upper.gens U.upper.generated h hi t.1 t.2)
  else
    have h : ¬ Kills N.action U.upper.group :=
      fun hk => he ((N.linearTest_iff _).mpr (by rw [U.upper.generated]; exact hk))
    have hp := U.kind.resolve_left (fun ha => h (abelian_silent x.cocycle hi hn hb ha))
    exact .inr ⟨B,U.upper,hb,h,hp.2,hp.1,U.seed,(U.witness hp.1).1,(U.witness hp.1).2⟩

def scan (k : ℕ) (B : Node N.G (Fintype.card P)) (hb : Silent N.action x.f B.group)
    (hc : Nat.card N.G ≤ 2^k * Nat.card B.group) : x.SearchResult k := by
  have hB := x.proper B hn hb
  cases k with
  | zero =>
    rw [pow_zero,one_mul] at hc
    exact False.elim (hB (B.group.eq_top_of_card_eq (le_antisymm B.group.card_le_card_group hc)))
  | succ k =>
    let U := B.oneStep N.domain N.gens N.generated hB
    match he : x.visible U.upper with
    | some g =>
      exact ⟨x.stop hi hn B hb U g he,1,U.steps,Nat.succ_pos _,by rw [one_mul]; exact U.bound⟩
    | none =>
      have h : Nat.card N.G ≤ 2^k * Nat.card U.upper.group := by
        rw [pow_succ,mul_assoc] at hc
        exact hc.trans (Nat.mul_le_mul_left _ (subgroup_doubles U.strict))
      let r := scan k U.upper (x.silent U.upper hi hn he) h
      exact ⟨r.out,r.rounds+1,r.steps+U.steps,Nat.succ_le_succ r.length,
        by rw [Nat.succ_mul]; exact Nat.add_le_add r.bound U.bound⟩

def first : x.SearchResult (Fintype.card P ^ 2) :=
  x.scan hi hn _ (B := Node.bot N.G (Fintype.card P)) (by
    change Silent N.action x.f ⊥
    exact ⟨fun g hg => (mem_bot.mp hg).symm ▸ N.action.act_one,
      fun g hg => (mem_bot.mp hg).symm ▸ N.action.cocycle_one x.f x.cocycle⟩)
    (by
      have hc := card_le_degree_pow N.π N.faithful
      rw [← pow_two,show Nat.card P = Fintype.card P from Nat.card_eq_fintype_card] at hc
      exact hc.trans (Nat.le_mul_of_pos_right _ Nat.card_pos))

end GI.Vector.Affine.Job
