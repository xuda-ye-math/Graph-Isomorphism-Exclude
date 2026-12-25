module

public import GITheory.FPT.Ledger
public import GIReduce.Abelian.Preliminary.Quartic.GeneralCenters.Script

@[expose] public section

/-!
# Assembly and compression of the split reply

The first test is fixed before any service reply. The later tests
are determined adaptively. The final answer is compressed on the
original permutation domain, independently of all correctness gates.
-/

noncomputable section

namespace GI.Abelian.Preliminary.GeneralCenters

open GI.Service GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe u i

variable {n t d : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} [DecidableEq I]
    (C : Cover.Chart H Q I n) (q : H →* G) (π : G →* Q) (B : List H)
    (z : Test H) (gate : Prop) {j : Internal d} {R : Frame j} {c : Rules}
    {F : Branch.{u,i,0}} {x : F.Node}
    (go : F.Calls (fun y : R.Request c => y.val.Reply) x)
    (m work calls : ℕ)

abbrev Start := Branch.Fragment go (Tables.Answer H)
  (fun a => gate → (first C z).Correct a) True 0 0 (work / 6) (calls / 6)

def fixed (a : Start C z gate go work calls) (y : Test H) :
    Branch.Fragment go (Tables.Answer H) (fun b => gate → y.Correct b)
      (y = first C z) 0 0 (work / 6) (calls / 6) where
  body := a.body
  visits := a.visits
  valid f hy hf hr := by
    rw [hy]
    exact a.valid f trivial hf hr
  localCost f _ := a.localCost f trivial
  requests f _ := a.requests f trivial
  fourth f _ := a.fourth f trivial

variable {C q π} {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)] [Fintype I]
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e) (hs : C.selected = true)
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) (hb : listGroup B = ⊤)

def assemble (start : Start C z gate go work calls)
    (second : ∀ y : Test (H × H), Branch.Fragment go (Tables.Answer (H × H)) (fun b => gate → y.Correct b)
      (Ready q π.ker C.residual y) (GI.CFSG.Scale.ledger * m) 0 (work / 3) (calls / 3))
    (last : ∀ p, Branch.Fragment go (Tables.Answer (H × H)) (C.gated q gate (.centers p))
      True (GI.CFSG.Scale.ledger * m) 0 (work / 3) (calls / 3)) :
    Controller go (script C B z) (good C q gate) (GI.CFSG.Scale.ledger * m) work calls where
  guard := guard C q π z
  piece
    | .matching y => fixed C z gate go work calls start y
    | .ordinary y => second y
    | .centers p => last p
  inside := inside B z h hs equiv hb

def finish (moves : Moves π e)
    (full : gate → listGroup C.invisible ≤ listGroup z.right.generators)
    (D : Controller go (script C B z) (good C q gate) (GI.CFSG.Scale.ledger * m) work calls)
    (hk : (F.label x).kind = .preliminary) (hm : F.mass x = m) :
    Conditional go z gate n (reserve work) (reserve calls) where
  body := D.relax.body.bind fun a => .done (C.packed a)
  visits := D.relax.visits
  valid := by
    intro f hf hr hg
    unfold ValidShort at hf
    simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run,PairedController.body,Query.run_substitute,
      Test.Correct,C.packed_exact]
    exact GeneralCenters.exact B z gate h hs equiv hb moves full _
      (D.relax.valid f hf hr) hg
  compact := by
    intro f
    rw [Query.run_bind,Query.run]
    exact C.packed_compact _
  localCost := by
    intro f
    rw [Query.localCost_bind,Query.localCost,add_zero]
    obtain ⟨ha,hc⟩ := schedule C B z (D.relax.service f)
    simpa only [hc,zero_add] using D.work_bound f ha
  requests := by
    intro f
    rw [Query.requests_bind,Query.requests,List.append_nil]
    exact D.calls_bound f (schedule C B z _).1
  balanced := by
    intro f
    apply D.relax.balanced f hk _ (schedule C B z _).1
    rw [hm,Nat.cast_mul]

end GI.Abelian.Preliminary.GeneralCenters
