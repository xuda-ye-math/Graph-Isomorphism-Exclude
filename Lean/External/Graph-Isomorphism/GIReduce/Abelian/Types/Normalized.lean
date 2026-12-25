module

public import GIReduce.Abelian.Types.ReadTop
public import GIReduce.Abelian.Types.ChartAnswer

@[expose] public section

/-!
# Computing the single normalized preliminary question

The caller supplies generator lists on the synchronized group and the
original cover. Top values on chart elements are recovered by sifting.
The normalized request contains the two source subgroups with common
top and a representative with trivial top.
-/

namespace GI.Abelian.Types.ChartAnswer

open GI.Abelian.Preliminary GI.Faithful

variable {U Q : Type*} [Group U] [Group Q] {m n : ℕ}
    (π : U →* Q) (φ : U →* Equiv.Perm (Fin n)) (hk : φ.ker ≤ π.ker)
    (s : List U) (hs : listGroup s = ⊤)
    (u : Q →* Equiv.Perm (Fin m)) (hu : Function.Injective u)

def dialogue (a : Request φ.range) :=
  a.dialogue (readTop π φ hk s hs u hu) (lifts π φ hk s hs u hu a)

variable (A : ∀ a : Request φ.range, a.Reply)

def run (a : Request φ.range) := (dialogue π φ hk s hs u hu a).run A

theorem run_length (a : Request φ.range) (b : GeneratorCoset φ.range) (n' : ℕ)
    (hb : run π φ hk s hs u hu A a = some b)
    (hA : ∀ a', a' ∈ (dialogue π φ hk s hs u hu a).requests A →
      ∀ c, A a' = some c → c.generators.length ≤ n') :
    b.generators.length ≤ n' :=
  a.restore_length _ (lifts π φ hk s hs u hu a) _ n' (hA _ List.mem_cons_self) b hb

theorem first_length (a : Request φ.range) (b : Request φ.range)
    (hb : b ∈ (dialogue π φ hk s hs u hu a).requests A) :
    b.first.length ≤ a.second.generators.length + (a.first.length + (m+n)*(n+m)) ∧
      b.second.generators.length = a.second.generators.length := by
  rw [dialogue,Request.single_request,List.mem_singleton] at hb
  subst b
  rw [(a.rebase_size _ (lifts π φ hk s hs u hu a)).1]
  exact ⟨Nat.add_le_add_left (kernel_bound π φ hk s hs u hu a) _,(a.rebase_size _ _).2⟩

variable {G I : Type*} [Group G] {K : I → Type*} [∀ i, Group (K i)]
    (q : U →* G) (hq : φ.ker ≤ q.ker) (t : G →* Q) (he : π = t.comp q)
    (e : t.ker ≃* (∀ i, K i)) (a : Request φ.range)
    (ha : Covers t e (a.left.map (chartDenote q φ hq)))
    (hb : Independent t e (a.right.map (chartDenote q φ hq)))
    (hf : a.left.map (t.comp (chartDenote q φ hq)) = ⊤)

include he ha hb hf in
theorem normalized (b : Request φ.range)
    (hb' : b ∈ (dialogue π φ hk s hs u hu a).requests A) :
    b.Normalized (chartDenote q φ hq) t e := by
  rw [dialogue,Request.single_request,List.mem_singleton] at hb'
  subst b
  have ht := top_comp π φ hk s hs u hu q hq t he
  exact a.rebase_direct _ _ _ _ ht (by rw [ht]; exact hf) e ha hb

include he ha hb hf in
theorem run_eq
    (hA : ∀ b ∈ (dialogue π φ hk s hs u hu a).requests A,
      b.Normalized (chartDenote q φ hq) t e → b.Good (chartDenote q φ hq) (A b)) :
    a.Good (chartDenote q φ hq) (run π φ hk s hs u hu A a) := by
  have ht := top_comp π φ hk s hs u hu q hq t he
  exact a.dialogue_correct _ _ _ _ _ ht (by rw [ht]; exact hf) e ha hb hA

end GI.Abelian.Types.ChartAnswer
