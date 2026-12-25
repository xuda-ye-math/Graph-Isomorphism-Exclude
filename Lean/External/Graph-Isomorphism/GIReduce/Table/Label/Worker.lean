module

public import GIReduce.Table.Label.TerminalPrice

@[expose] public section

/-!
# Interface for recursive label matching

Only listed row and column pairs need to agree with the mathematical
table. This lets the implementation store an empty cell elsewhere.
Correctness requires valid replies on the visited trace. Compactness
is unconditional so an invalid reply cannot enlarge a later request.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G}
    {M K : Subgroup H}

def Agrees (L : Side H I) (B : Side H J) (c : Grid H I J) (T : I → J → Set H) :=
  ∀ i ∈ L.rows, ∀ j ∈ B.rows, values c i j = T i j

structure Sound (M K : Subgroup H) (L : Side H I) (B : Side H J)
    (T : I → J → Set H) : Prop where
  left : L.Distinct M
  right : B.Distinct M
  source : L.Common K
  target : B.Common K
  rect : Rectangle T
  moves : Moves L B T M

abbrev Worker (R : Numbered d s G) (r : Rates) (t : Tables.Input G) (H I J : Type) :=
  Side H I → Side H J → Grid H I J → Cmd R r t (Answer H)

namespace Worker

variable (f : Replies R r t) (call : Worker R r t H I J)

def Correct (M K : Subgroup H) :=
  ∀ L B c T, Sound M K L B T → Agrees L B c T → Valid f (call L B c) →
    Exact ((call L B c).run f) (Match L B T)

def CompactAnswers := ∀ L B c, Compact s ((call L B c).run f)

end Worker

namespace Point

variable (S : Scope R H) (hd : 1 ≤ d) (p : Point M K) (f : Replies R r t)

theorem pad_agrees (L : Side H I) (B : Side H J) (c : Grid H I J) (T : I → J → Set H)
    (ha : Agrees L B c T) : entries (p.pad S L B c) = p.padded L B T := by
  rw [p.pad_values S]
  funext x y
  unfold padded
  cases hi : p.lookup L x <;> cases hj : p.lookup B y
  · rfl
  · rfl
  · rfl
  · exact ha _ (p.found L hi).1 _ (p.found B hj).1

theorem correct : Worker.Correct f (p.solve (I := I) (J := J) S r t hd) M K := by
  intro L B c T h ha hv
  rw [Valid, solve, Query.requests] at hv
  have hb := (valid_bind f _ _).mp hv
  have hp := p.pad_agrees S L B c T ha
  have hm := p.compatible L B T h.rect h.moves
  have hc := p.cluster_exact S r t hd _ f (hp.symm ▸ hm) hb.1
  rw [hp] at hc
  rw [solve,Query.run,Query.run_bind, ← p.exact L B T h.left h.source h.right h.target h.moves,
    ← p.layer.solutions, ← hc]
  exact Frontier.solve_exact S r t hd _ p.outer f (hc.symm ▸ p.layer.compatible hm) hb.2

end Point

end GI.Tables.Label
