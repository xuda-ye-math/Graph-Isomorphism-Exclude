module

public import GIE.Model.Encoding
public import GIModel.FullReply

@[expose] public section

/-! # The witness and both full automorphism groups on independently sized domains -/

namespace GIE

open GI

variable {r s n : ℕ} {G : SimpleGraph (Fin r)} {H : SimpleGraph (Fin s)}

theorem order_eq (e : Fin r ≃ Fin s) : r = s := by
  simpa using Fintype.card_congr e

def bijection (r s : ℕ) : Codec (Fin r ≃ Fin s) :=
  if h : r = s then h ▸ Codec.permutation r
  else ⟨fun f => (h (order_eq f)).elim,fun _ => none,fun _ f => (h (order_eq f)).elim⟩

@[simp] theorem bijection_self (r : ℕ) : bijection r r = Codec.permutation r := by
  simp [bijection]

abbrev FullReply (r s : ℕ) := Option (Fin r ≃ Fin s) ×
  List (Equiv.Perm (Fin r)) × List (Equiv.Perm (Fin s))

def reply (r s : ℕ) : Codec (FullReply r s) :=
  (bijection r s).option.pair ((Codec.permutation r).list.pair (Codec.permutation s).list)

@[simp] theorem reply_self (r : ℕ) : reply r r = Codec.fullReply r := by
  unfold reply Codec.fullReply Codec.answer
  rw [bijection_self]

def Correct (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s)) :
    Option (Fin r ≃ Fin s) → Prop
  | none => ¬ Nonempty (G ≃g H)
  | some e => ∀ i j, G.Adj i j ↔ H.Adj (e i) (e j)

def FullCorrect (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s)) (z : FullReply r s) :
    Prop := Correct G H z.1 ∧ GeneratesAut G z.2.1 ∧ GeneratesAut H z.2.2

def FullAnswers (p : RAM.Program) (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s))
    (input : Bits) (limit : ℕ) : Prop :=
  ∃ z : FullReply r s, FullCorrect G H z ∧ RAM.RunsIn p input ((reply r s).put z) limit

theorem fullAnswers_iff {p : RAM.Program} {w : Bits} {t : ℕ} :
    FullAnswers p G H w t ↔
      ∃ out z, RAM.RunsIn p w out t ∧ (reply r s).decode out = some z ∧ FullCorrect G H z := by
  constructor
  · rintro ⟨z,hz,run⟩
    exact ⟨_,z,run,(reply r s).decode_put z,hz⟩
  · rintro ⟨out,z,run,hz,correct⟩
    rw [(reply r s).decode_iff.mp hz] at run
    exact ⟨z,correct,run⟩

theorem no_suffix (x y : FullReply r s) (tail : Bits)
    (h : (reply r s).put x ++ tail = (reply r s).put y) : x = y ∧ tail = [] := by
  have e := (reply r s).read_put x tail
  rw [h, ← List.append_nil ((reply r s).put y), Codec.read_put] at e
  exact (Option.some.inj e).symm |> Prod.mk.inj

theorem fullCorrect_self {G H : SimpleGraph (Fin n)} (z : FullReply n n) :
    FullCorrect G H z ↔ GI.FullCorrect G H z := by
  rcases z with ⟨_ | e,u,v⟩ <;> exact Iff.rfl

theorem fullAnswers_self {G H : SimpleGraph (Fin n)} {p : RAM.Program} {w : Bits} {t : ℕ} :
    FullAnswers p G H w t ↔ GI.FullAnswers p G H w t := by
  unfold FullAnswers GI.FullAnswers
  rw [reply_self]
  exact exists_congr fun z => and_congr_left' (fullCorrect_self z)

theorem correct_unequal (hne : r ≠ s) : Correct G H none := by
  rintro ⟨e⟩
  exact hne (order_eq e.toEquiv)

theorem reply_unequal (hne : r ≠ s) (z : FullReply r s) :
    z.1 = none ∧ FullCorrect G H z ↔
    GeneratesAut G z.2.1 ∧ GeneratesAut H z.2.2 := by
  obtain ⟨_ | e,u,v⟩ := z
  · exact ⟨fun h => h.2.2,fun h => ⟨rfl,correct_unequal hne,h⟩⟩
  · exact (hne (order_eq e)).elim

theorem exact_witness {z : FullReply r s} (h : FullCorrect G H z) :
    (z.1 = none ↔ ¬ Nonempty (G ≃g H)) ∧
    (∀ f, z.1 = some f → ∀ i j, G.Adj i j ↔ H.Adj (f i) (f j)) := by
  have hw := h.1
  cases e : z.1 with
  | none =>
    rw [e] at hw
    exact ⟨⟨fun _ => hw,fun _ => rfl⟩,fun _ he => nomatch he⟩
  | some f =>
    rw [e] at hw
    refine ⟨⟨(fun h => nomatch h),fun hn => ?_⟩,?_⟩
    · exact (hn ⟨{ toEquiv := f, map_rel_iff' := (hw _ _).symm }⟩).elim
    · rintro g e
      cases e
      exact hw

/-- Each returned generating set parameterizes the entire witness set. -/
theorem full_cosets {z : FullReply r s} (h : FullCorrect G H z)
    {f : Fin r ≃ Fin s} (hf : z.1 = some f) (g : Fin r ≃ Fin s) :
    (Correct G H (some g) ↔
      ∃ a : Equiv.Perm (Fin r), a ∈ Subgroup.closure {u | u ∈ z.2.1} ∧ g = a.trans f) ∧
    (Correct G H (some g) ↔
      ∃ b : Equiv.Perm (Fin s), b ∈ Subgroup.closure {u | u ∈ z.2.2} ∧ g = f.trans b) := by
  have iso := (exact_witness h).2 f hf
  constructor
  · constructor
    · intro hg
      refine ⟨g.trans f.symm,(h.2.1.2 _).mpr ?_,by ext i; simp⟩
      intro i j
      exact (hg i j).trans (by simpa using
        (iso (f.symm (g i)) (f.symm (g j))).symm)
    · rintro ⟨a,ha,rfl⟩ i j
      exact ((h.2.1.2 _).mp ha i j).trans (iso _ _)
  · constructor
    · intro hg
      refine ⟨f.symm.trans g,(h.2.2.2 _).mpr ?_,by ext i; simp⟩
      intro i j
      exact (show H.Adj i j ↔ G.Adj (f.symm i) (f.symm j) by
        simpa using (iso (f.symm i) (f.symm j)).symm).trans (hg _ _)
    · rintro ⟨b,hb,rfl⟩ i j
      exact (iso i j).trans ((h.2.2.2 _).mp hb _ _)

end GIE
