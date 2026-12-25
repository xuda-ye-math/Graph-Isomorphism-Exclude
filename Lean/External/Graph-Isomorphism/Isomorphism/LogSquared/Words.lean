module

public import Isomorphism.LogSquared.Evaluator
public import Isomorphism.Enumeration.Evaluator

@[expose] public section

/-!
# Reading the measured specification without the abstract codecs

Both outputs begin with a bit. Only a positive bit is followed by one
permutation. Two length-prefixed lists of permutations always follow.
-/

namespace GI.LogSquared
open EnumerationEvaluator

variable {n : ℕ}

def generators (l : List (Equiv.Perm (Fin n))) : Bits :=
  field l.length ++ l.flatMap fun (p : Equiv.Perm (Fin n)) => labels (List.ofFn p)

def rawGroup (G : SimpleGraph (Fin n)) (l : List (Equiv.Perm (Fin n))) : Prop :=
  l.length ≤ (n+1)^2 ∧ ∀ p : Equiv.Perm (Fin n),
    p ∈ Subgroup.closure {a | a ∈ l} ↔ ∀ i j, G.Adj i j ↔ G.Adj (p i) (p j)

def rawReply (G H : SimpleGraph (Fin n)) (w : Bits) : Prop :=
  ∃ l r, rawGroup G l ∧ rawGroup H r ∧
    ((w = false :: (generators l ++ generators r) ∧
      ∀ p : Equiv.Perm (Fin n), ¬ (∀ i j, G.Adj i j ↔ H.Adj (p i) (p j))) ∨
    ∃ p : Equiv.Perm (Fin n),
      w = true :: (labels (List.ofFn p) ++ (generators l ++ generators r)) ∧
      ∀ i j, G.Adj i j ↔ H.Adj (p i) (p j))

theorem raw_iff (G H : SimpleGraph (Fin n)) (w : Bits) :
    rawReply G H w ↔ ∃ z, w = (Codec.fullReply n).put z ∧ FullCorrect G H z := by
  constructor
  · rintro ⟨l,r,hl,hr,⟨hw,h⟩ | ⟨p,hw,h⟩⟩
    · refine ⟨(none,l,r),hw,?_,hl,hr⟩
      rintro ⟨e⟩
      exact h e.toEquiv (correct_of_iso e)
    · exact ⟨(some p,l,r),hw,h,hl,hr⟩
  · rintro ⟨⟨_ | p,l,r⟩,hw,h,hl,hr⟩
    · exact ⟨l,r,hl,hr,Or.inl ⟨hw,fun p hp => h ⟨isoOfCorrect (σ := p) hp⟩⟩⟩
    · exact ⟨l,r,hl,hr,Or.inr ⟨p,hw,h⟩⟩

theorem pointwise_iff (p : RAM.Program) (a b : ℕ) :
    FullBound p a b ↔
    ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
      (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
      (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
      let w := wire r s
      let d := max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)
      let limit := 2 ^ (a * Nat.clog 2 (d+2)^2) * (n+2)^b
      ∃ c final, RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
          some (c, final) ∧
        w.length + c + (final.reg 1).length ≤ limit ∧ rawReply G H (final.reg 1) := by
  rw [measured_iff]
  constructor
  · intro h n G H r s hr hs
    obtain ⟨c,t,z,run,cost,out,ok⟩ := h n G H r s hr hs
    dsimp only
    rw [wire_eq]
    exact ⟨c,t,run,cost,(raw_iff _ _ _).mpr ⟨z,out,ok⟩⟩
  · intro h n G H r s hr hs
    have h' := h n G H r s hr hs
    dsimp only at h'
    rw [wire_eq] at h'
    obtain ⟨c,t,run,cost,ok⟩ := h'
    obtain ⟨z,out,hz⟩ := (raw_iff _ _ _).mp ok
    exact ⟨c,t,z,run,cost,out,hz⟩

end GI.LogSquared
