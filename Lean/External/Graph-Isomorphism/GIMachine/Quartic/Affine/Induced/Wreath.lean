module

public import GIMachine.First.Wreath.Emit
public import GIMachine.First.Scan.Permutations
public import GIReduce.Vector.Affine.Assembly.Intersection

@[expose] public section

/-!
# Writing the exact numbered wreath permutation

The outer table comes first. Each following block uses the permutation
stored at its destination. The construction also works when one of
the two domains is empty.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula GI.Faithful GI.Vector.Affine GI.RAM.First.Blocks

variable {q s : ℕ}

def wreathWord (z : Wreath (Perm s) (Fin q)) :=
  Codec.nat.put (q+q*s) ++
    ((List.ofFn (fun i => Codec.nat.put ((z.outer i).val+1))).flatten ++
      (List.ofFn (fun i => (List.ofFn (fun j =>
        Codec.nat.put (q + (s * (z.outer i).val + (z.base (z.outer i) j).val) + 1))).flatten)).flatten)

private theorem fin_emit {n : ℕ} {f : ℕ → Bits} {g : Fin n → Bits}
    (h : ∀ i : Fin n, f i.val = g i) :
    (List.range n).flatMap f = (List.ofFn g).flatten := by
  rw [emit_fin h,List.flatMap_def,← List.ofFn_eq_map]

theorem wreath_eq (z : Wreath (Perm s) (Fin q)) :
    wreathWord z = (Codec.permutation (q+q*s)).put (number (Short.ambient s) q z) := by
  let o := Scan.value z.outer
  let b := fun i => if h : i < q then Scan.value (z.base ⟨i,h⟩) else fun _ => 0
  have ho (i : Fin q) : o i.val = (z.outer i).val := Scan.value_eq _ _
  have hb (i : Fin q) (j : Fin s) : b i.val j.val = (z.base i j).val := by
    simp only [b,dite_eq_left i.isLt, Scan.value_eq]
  rw [← emit_eq (Short.ambient s) z o b ho hb,wreathWord,emit]
  apply congrArg (List.append _)
  apply congrArg₂ List.append
  · exact (fin_emit (fun i => congrArg (fun k => Codec.nat.put (k+1)) (ho i))).symm
  symm
  apply fin_emit
  intro i
  rw [ho]
  apply fin_emit
  intro j
  rw [hb]

theorem wreath {α : Type} {Γ : Context α} {s q : α → ℕ}
    (z : ∀ a, Wreath (Perm (s a)) (Fin (q a))) (hs : Num Γ s) (hq : Num Γ q)
    (ho : Scan.Table Γ (fun a => (z a).outer))
    (hb : Scan.Table (Γ.bindFin q) (fun t => (z t.1).base ((z t.1).outer t.2))) :
    Scan.Table Γ (fun a => number (Short.ambient (s a)) (q a) (z a)) := by
  let t := fun a : Σ a, Fin (q a) => s a.1
  have he := (ho.liftFin q).apply (j := Sigma.snd) (Num.finIndex Γ q)
  have first := Word.tabulateFin hq (f := fun a i => Codec.nat.put (((z a).outer i).val+1))
    (he.add (Num.const _ 1)).put
  have tb := (hb.liftFin t).apply (j := Sigma.snd) (Num.finIndex (Γ.bindFin q) t)
  have second := Word.tabulateFin hq (f := fun a i => (List.ofFn (fun j =>
      Codec.nat.put (q a + (s a * ((z a).outer i).val + ((z a).base ((z a).outer i) j).val)
        + 1))).flatten) (Word.tabulateFin (hs.liftFin q) (f := fun a j =>
      Codec.nat.put (q a.1 + (s a.1 * ((z a.1).outer a.2).val +
        ((z a.1).base ((z a.1).outer a.2) j).val) + 1))
      ((((hq.liftFin q).liftFin t).add ((((hs.liftFin q).mul he).liftFin t).add tb)).add
        (Num.const _ 1)).put)
  exact ((hq.add (hq.mul hs)).put.append (first.append second)).congr fun a => wreath_eq _

end GI.RAM.First.Quartic.Inflation.Affine.Induced
