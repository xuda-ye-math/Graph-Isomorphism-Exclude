module

public import GIReduce.Table.Fixed.Split.Node

@[expose] public section

/-!
# Testing a list of potential normal generators

A successful test gives a strictly intermediate normal subgroup, with
short generators computed by repeated conjugation and sifting. A failed
search certifies a chief step whenever the list meets the nonidentity
part of every proper nontrivial normal section in the interval.
-/

namespace GI.Tables.Fixed.Node

variable {d k : ℕ} {x : ImageTask d k} (B U : Node x)

def grow (g : x.P) : Node x where
  group := Subgroup.normalClosure {z | z ∈ g :: B.gens}
  normal := inferInstance
  gens := NormalList.compute (RightAction.ofPerm x.P.subtype)
    (List.finRange x.b) x.gens (g :: B.gens)
  generated := NormalList.correct _ _ _ _ (by
    rw [RightAction.toPerm_ofPerm]; exact x.P.subtype_injective) List.mem_finRange x.generated
  length := by
    have h := NormalList.length_le (RightAction.ofPerm x.P.subtype)
      (List.finRange x.b) x.gens (g :: B.gens)
      (by rw [RightAction.toPerm_ofPerm]; exact x.P.subtype_injective) List.mem_finRange
      (Fintype.card (Fin x.b) * Fintype.card (Fin x.b))
    simpa only [NormalList.compute, Nat.card_fin, Nat.pow_two] using h

theorem mem_grow (g : x.P) : g ∈ (B.grow g).group :=
  Subgroup.subset_normalClosure List.mem_cons_self

theorem le_grow (g : x.P) : B.group ≤ (B.grow g).group := by
  rw [← B.generated, listGroup, Subgroup.closure_le]
  exact fun _ h => Subgroup.subset_normalClosure (List.mem_cons_of_mem g h)

theorem grow_le {g : x.P} {K : Subgroup x.P} [K.Normal] (h : B.group ≤ K) (hg : g ∈ K) :
    (B.grow g).group ≤ K := by
  apply Subgroup.normalClosure_le_normal
  rw [← B.generated, listGroup, Subgroup.closure_le] at h
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hg
  · exact h hz

def Witness (g : x.P) :=
  g ∈ U.group ∧ g ∉ B.group ∧ ¬ U.group ≤ (B.grow g).group

def test (g : x.P) := U.contains g && !B.contains g && !U.included (B.grow g)

theorem test_iff (g : x.P) : B.test U g ↔ B.Witness U g := by
  simp only [test, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    contains_iff, included_iff, Witness, and_assoc]

def find (l : List x.P) := l.find? (B.test U)

theorem found {l : List x.P} {g : x.P} (h : B.find U l = some g) : B.Witness U g :=
  (B.test_iff U g).mp (List.find?_some h)

theorem absent {l : List x.P} (h : B.find U l = none) (g : x.P) (hg : g ∈ l) :
    ¬ B.Witness U g := fun he => List.find?_eq_none.mp h _ hg ((B.test_iff U _).mpr he)

def split (h : B.group < U.group) (g : x.P) (w : B.Witness U g) : Verdict B U :=
  .split (B.grow g)
    (lt_of_le_not_ge (B.le_grow g) (fun e => w.2.1 (e (B.mem_grow g))))
    (lt_of_le_not_ge (B.grow_le h.le w.1) w.2.2)

def Hits (l : List x.P) : Prop :=
  ∀ K : Subgroup x.P, K.Normal → B.group < K → K < U.group → ∃ g ∈ l, g ∈ K ∧ g ∉ B.group

theorem chief (h : B.group < U.group) {l : List x.P} (hl : B.Hits U l)
    (hn : B.find U l = none) : ChiefStep B.group U.group := by
  refine ⟨h, fun K hK hb hu => ?_⟩
  by_cases he : K = B.group
  · exact Or.inl he
  by_cases hf : K = U.group
  · exact Or.inr hf
  have hku := lt_of_le_of_ne hu hf
  obtain ⟨g, hg, hk, hg'⟩ := hl K hK (lt_of_le_of_ne hb (Ne.symm he)) hku
  exact (B.absent U hn g hg ⟨hu hk, hg', fun he => hku.not_ge (he.trans (B.grow_le hb hk))⟩).elim

def decideBy (h : B.group < U.group) (l : List x.P) (hl : B.Hits U l) : Verdict B U :=
  match e : B.find U l with
  | none => .chief (B.chief U h hl e)
  | some g => B.split U h g (B.found U e)

end GI.Tables.Fixed.Node
