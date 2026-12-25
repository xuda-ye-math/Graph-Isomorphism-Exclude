module

public import Isomorphism.LogSquared.ExplicitRAM.Branch
public import GITheory.Bound.LogSquared.Arithmetic

@[expose] public section

/-!
# A single polynomial-time preparation program

Keep the original quotient parameter and the entire denominator
in front of the numbered packet. Neither can be recovered from the
row action in general. The only external input is the specified word.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Quartic.Large.Linear.Jobs.Transport

variable {α β : Type} {Γ : Context α} {v n : α → ℕ} {c : ∀ i, Cover (Fin (v i))}


def prepared {m : ℕ} (d : ℕ) (C : Cover (Fin m)) (q : Request C) :=
  Codec.nat.put d ++ ((Codec.permutation m).list.put (C.relations.map C.group.subtype) ++
    packet d C q)

theorem prepare_word {d : α → ℕ} {q : ∀ i, Request (c i)}
    (h : Word Γ (fun i => input (d i) (c i) (q i))) :
    Word Γ (fun i => prepared (d i) (c i) (q i)) := by
  obtain ⟨hd,hc,hw⟩ := read h
  exact hd.put.append (Word.append hc.relations (hc.dispatch (d := d) hw))

structure Instance where
  d : ℕ
  m : ℕ
  C : Cover (Fin m)
  q : Request C

def Instance.before (x : Instance) := input x.d x.C x.q
def Instance.after (x : Instance) := prepared x.d x.C x.q

theorem transform : Transform Instance.before Instance.after :=
  fun e h => prepare_word (c := fun i => (e i).C) (q := fun i => (e i).q)
    (d := fun i => (e i).d) h

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k d m : ℕ) (C : Cover (Fin m))
      (q : Request C) (s : State), high k s →
      RunsTo (P k) (s.set 0 (input d C q)) (s.set 0 (prepared d C q)) (A*(size d C q+1)^b) := by
  obtain ⟨P,A,b,h⟩ := Transform.program transform
  refine ⟨P,A,b,fun k d m C q s hs => ?_⟩
  have hn : (input d C q).length ≤ size d C q := by unfold size; omega
  exact (h k ⟨d,m,C,q⟩ s hs).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) b))

theorem paid :
    ∃ (P : ℕ → Program) (t : ℕ), ∀ (k d m : ℕ) (C : Cover (Fin m))
      (q : Request C) (s : State), high k s →
      RunsTo (P k) (s.set 0 (input d C q)) (s.set 0 (prepared d C q))
        (LogSquaredBudget 0 t (size d C q) d) := by
  obtain ⟨P,A,b,h⟩ := program
  refine ⟨P,A+b,fun k d m C q s hs => ?_⟩
  apply (h k d m C q s hs).mono
  have hb : (size d C q+1)^b ≤ LogSquaredBudget 0 b (size d C q) d := by
    rw [LogSquaredBudget.scale,pow_zero,one_mul]
    exact Nat.pow_le_pow_left (Nat.le_succ _) _
  exact LogSquaredBudget.product (LogSquaredBudget.constant A _ _) hb

end GI.LogSquared.Explicit.Wire
end
