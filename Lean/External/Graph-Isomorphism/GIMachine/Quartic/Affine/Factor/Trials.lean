module

public import GIMachine.Quartic.Affine.Factor.Trace
public import GIMachine.Quartic.Affine.Factor.Roster

@[expose] public section

/-!
# Ordered trace tests

Traverse the basis, monomial exponents, trace lengths and prime-field
scalars in that order. Each gcd occupies one framed polynomial record.
The outer degree can be zero, in which case the loop emits no records.
-/

noncomputable section

namespace GI.RAM.Quartic.Factor

open Module Polynomial GI.FiniteAlgebra Formula Elimination Nonunit First.Image

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    {f g : ∀ a, (L a)[X]} {x : ∀ a, L a} {n : α → ℕ}

private theorem loop (hn : Num Γ n) {w : ∀ a, Fin (n a) → Bits}
    (hw : Word (Γ.bindFin n) (fun z => w z.1 z.2)) :
    Word Γ (fun a => (List.finRange (n a)).flatMap (w a)) :=
  (Word.tabulateFin hn (f := w) hw).congr fun _ => by rw [List.ofFn_eq_map,List.flatMap_def]

private theorem grid {i j k m : α → ℕ} (hi : Num Γ i) (hj : Num Γ j)
    (hk : Num Γ k) (hm : Num Γ m)
    (w : ∀ a, Fin (i a) × Fin (j a) × Fin (k a) × Fin (m a) → Bits)
    (hw : Word ((((Γ.bindFin i).bindFin fun z => j z.1).bindFin
      fun z => k z.1.1).bindFin fun z => m z.1.1.1)
      (fun z => w z.1.1.1.1 (z.1.1.1.2,z.1.1.2,z.1.2,z.2))) :
    Word Γ (fun a => ((List.finRange (i a)) ×ˢ ((List.finRange (j a)) ×ˢ
      ((List.finRange (k a)) ×ˢ List.finRange (m a)))).flatMap (w a)) := by
  let j' := fun z : Σ a, Fin (i a) => j z.1
  let k' := fun z : Σ y, Fin (j' y) => k z.1.1
  have ha := loop (((hm.liftFin i).liftFin j').liftFin k')
    (w := fun z d => w z.1.1.1 (z.1.1.2,z.1.2,z.2,d)) hw
  have hb := loop ((hk.liftFin i).liftFin j')
    (w := fun z c => (List.finRange (m z.1.1)).flatMap fun d =>
      w z.1.1 (z.1.2,z.2,c,d)) ha
  have hc := loop (hj.liftFin i) (w := fun z b =>
    (List.finRange (k z.1)).flatMap fun c =>
      (List.finRange (m z.1)).flatMap fun d => w z.1 (z.2,b,c,d)) hb
  apply (loop hi (w := fun a u => (List.finRange (j a)).flatMap fun b =>
    (List.finRange (k a)).flatMap fun c =>
      (List.finRange (m a)).flatMap fun d => w a (u,b,c,d)) hc).congr
  intro a
  simp only [SProd.sprod,List.product,List.flatMap_assoc,List.flatMap_map]

variable [∀ a, DecidableEq (L a)]

theorem Written.trials (hf : Written Γ b f) (v : Visible Γ b) :
    Roster Γ b (fun a => GI.FiniteAlgebra.trials (p a) (b a) (f a)) := by
  let d := fun a => (f a).natDegree
  let k := fun a => e a * d a
  let ds := fun z : Σ a, Fin (e a) => d z.1
  let ks := fun z : Σ y, Fin (ds y) => k z.1.1
  let ps := fun z : Σ y, Fin (ks y) => p z.1.1.1
  let w := fun a (z : Fin (e a) × Fin (d a) × Fin (k a) × Fin (p a)) =>
    Driver.frame (code (b a) (EuclideanDomain.gcd (f a)
      (traceTest (f a) (C (b a z.1) * X ^ z.2.1.val) z.2.2.1.val (z.2.2.2.val : ZMod (p a)))))
  have hk := v.size.mul hf.degree
  have hn : Num Γ (fun a => (GI.FiniteAlgebra.trials (p a) (b a) (f a)).length) :=
    (v.prime.mul (hk.mul hk)).congr fun _ => by rw [trials_length,pow_two]
  have v' := (((v.liftFin e).liftFin ds).liftFin ks).liftFin ps
  have f' := (((hf.liftFin e).liftFin ds).liftFin ks).liftFin ps
  have hi := (((Num.finIndex Γ e).liftFin ds).liftFin ks).liftFin ps
  have hj := ((Num.finIndex (Γ.bindFin e) ds).liftFin ks).liftFin ps
  have ht := (Num.finIndex ((Γ.bindFin e).bindFin ds) ks).liftFin ps
  have hc := Num.finIndex (((Γ.bindFin e).bindFin ds).bindFin ks) ps
  have body := f'.trial v' (fun z => z.1.1.1.2) (fun z => z.1.1.2) hi hj ht hc
  have all := grid v.size hf.degree hk v.prime w (Aligned.Common.Fields.frame_word body.word)
  apply (hn.put.append all).congr
  intro a
  simp only [pack,GI.FiniteAlgebra.trials,List.flatMap_map,w,d,k]

end GI.RAM.Quartic.Factor
