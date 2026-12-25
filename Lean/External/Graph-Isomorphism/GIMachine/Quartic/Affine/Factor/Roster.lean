module

public import GIMachine.Quartic.Affine.Factor.Base
public import GIMachine.Quartic.Aligned.Common.Fields
public import GIReduce.Query.Bounds

@[expose] public section

/-!
# Ordered lists of polynomial words

Each record is framed independently. The count precedes the records,
so indexing and simultaneous replacement work with variable degrees
and retain repeated factors.
-/

noncomputable section

namespace GI.RAM.Quartic.Factor

open Module Polynomial GI.FiniteAlgebra Formula Elimination Nonunit First.Image

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    {f g : ∀ a, (L a)[X]} {x : ∀ a, L a} {n : α → ℕ}

open Aligned.Common

section Encoding

variable {q k : ℕ} [Fact q.Prime] {K : Type} [Field K] [Algebra (ZMod q) K]

def pack (B : Basis (Fin k) (ZMod q) K) (s : List K[X]) :=
  Codec.nat.put s.length ++ s.flatMap (fun P => Driver.frame (code B P))

def storage (p e m : ℕ) := m + 1 + m * (2 * capacity p (m + 1) e + 1)

theorem pack_size (B : Basis (Fin k) (ZMod q) K) (s : List K[X]) {m : ℕ}
    (hs : s.length ≤ m) (hd : ∀ P ∈ s, P.natDegree ≤ m) : (pack B s).length ≤ storage q k m := by
  rw [pack,List.length_append,Codec.nat_length]
  apply Nat.add_le_add (Nat.add_le_add_right hs _)
  apply le_trans _ (Nat.mul_le_mul_right _ hs)
  apply Query.flatMap_length_le
  intro P hP
  rw [Driver.frame_length]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (code_length B _ (hd P hP))) _

end Encoding

theorem storage_num (v : Visible Γ b) (hn : Num Γ n) :
    Num Γ (fun a => storage (p a) (e a) (n a)) :=
  (hn.add (Num.const _ 1)).add (hn.mul (((Num.const _ 2).mul
    (capacity_num v.prime (hn.add (Num.const _ 1)) v.size)).add (Num.const _ 1)))

def Roster (Γ : Context α) (b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a))
    (s : ∀ a, List (L a)[X]) : Prop := Word Γ (fun a => pack (b a) (s a))

namespace Roster

variable {s t : ∀ a, List (L a)[X]}

theorem word (hs : Roster Γ b s) : Word Γ (fun a => pack (b a) (s a)) := hs

theorem congr (hs : Roster Γ b s) (h : ∀ a, s a = t a) : Roster Γ b t := funext h ▸ hs

theorem reindex (hs : Roster Γ b s) {β : Type} (π : β → α) :
    Roster (Γ.reindex π) (fun z => b (π z)) (fun z => s (π z)) :=
  hs.word.reindex π

theorem count (hs : Roster Γ b s) : Num Γ (fun a => (s a).length) :=
  (First.Labels.readNat hs.word).1

theorem data (hs : Roster Γ b s) :
    Word Γ (fun a => (s a).flatMap (fun P => Driver.frame (code (b a) P))) :=
  (First.Labels.readNat hs.word).2

theorem get (hs : Roster Γ b s) (i : ∀ a, Fin (s a).length)
    (hi : Num Γ (fun a => (i a).val)) : Written Γ b (fun a => (s a).get (i a)) := by
  have hw : Word Γ (fun a => Aligned.Common.fields ((s a).map (code (b a)))) :=
    hs.data.congr fun _ => by rw [Aligned.Common.fields,List.flatMap_map]
  apply (Fields.read_word hw hi).congr
  intro a
  rw [Fields.read_fields _ _ (by rw [List.length_map]; exact (i a).isLt),List.getElem_map]
  rfl

theorem entries (hs : Roster Γ b s) :
    Written (Γ.bindFin fun a => (s a).length) (fun z => b z.1)
      (fun z => (s z.1).get z.2) := by
  let r := fun a => (s a).length
  have h : Roster (Γ.bindFin r) (fun z => b z.1) (fun z => s z.1) := hs.word.liftFin r
  exact h.get Sigma.snd (Num.finIndex Γ r)

theorem single (hf : Written Γ b f) : Roster Γ b (fun a => [f a]) := by
  apply ((Num.const Γ 1).put.append (Fields.frame_word hf.word)).congr
  intro a
  simp only [pack,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]

theorem pair (hf : Written Γ b f) (hg : Written Γ b g) :
    Roster Γ b (fun a => [f a,g a]) := by
  apply ((Num.const Γ 2).put.append ((Fields.frame_word hf.word).append
    (Fields.frame_word hg.word))).congr
  intro a
  simp only [pack,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]

theorem collect (hs : Roster Γ b s) (r : ∀ a, (L a)[X] → List (L a)[X])
    (hr : Roster (Γ.bindFin fun a => (s a).length) (fun z => b z.1)
      (fun z => r z.1 ((s z.1).get z.2))) :
    Roster Γ b (fun a => (s a).flatMap (r a)) := by
  have hn : Num Γ (fun a => ((s a).flatMap (r a)).length) := by
    apply (Num.sumFin hs.count (f := fun a i => (r a ((s a).get i)).length) hr.count).congr
    intro a
    rw [List.length_flatMap,← Fin.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map (s a) (fun i => (r a i).length))
  have h := First.Restrict.flatMap_word (l := s)
    (f := fun a g => (r a g).flatMap (fun P => Driver.frame (code (b a) P))) hs.count hr.data
  apply (hn.put.append h).congr
  intro a
  rw [pack,List.flatMap_assoc]

end Roster
end GI.RAM.Quartic.Factor
