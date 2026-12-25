module

public import GIE.Lists.Index

@[expose] public section

/-! # A comparison of weighted lists is exactly a matching of child occurrences -/

noncomputable section
namespace GIE.Lists

open GI GI.FiniteAlgebra.Transport GI.RAM.First.Quartic.Inflation GIE.Labels GIE.Machine GIE.Closure

variable {m b : ℕ}

namespace Index

variable {T : Index m b} {i j : Fin m} {g : Maps b}

theorem Law.equiv (h : T.Law) (a : T.used i) (c : T.used j) :
    move (T.row i 1).key g = (T.row j 1).key ↔ g ∈ T.arrows i j := by
  rw [h.key a,h.key c]
  have p := h.picked a
  constructor
  · intro e
    have q : T.ref i = T.ref j := Fin.ext (Codec.nat.injective (congrArg Prod.fst e))
    rw [← q] at e
    obtain ⟨f,hf⟩ := p.2
    have w : f*g ∈ T.arrows (T.ref i) j := by
      rw [← show {u | u*g⁻¹ ∈ T.arrows (T.ref i) i} = T.arrows (T.ref i) j from
        congrArg Prod.snd e,Set.mem_ofPred_eq,mul_inv_cancel_right]
      exact hf
    simpa only [inv_mul_cancel_left] using h.mul a p.1 c (h.inv p.1 a hf) w
  · intro z
    rw [← h.same a c z]
    refine Prod.ext rfl ?_
    ext f
    change f*g⁻¹ ∈ T.arrows (T.ref i) i ↔ f ∈ T.arrows (T.ref i) j
    exact ⟨fun r => by simpa using h.mul p.1 a c r z,
      fun r => h.mul p.1 c a r (h.inv a c z)⟩

def weight (P : Prop) : ℕ := by classical exact if P then 1 else 0

def batch (T : Index m b) (A : Fin m → Prop) :=
  List.ofFn fun i => T.row i (weight (A i))

def keys (T : Index m b) (A : Fin m → Prop) (g : Maps b) (i : Subtype A) :=
  move (T.row i.val 1).key g

theorem count (T : Index m b) (A : Fin m → Prop) (g : Maps b) (u : Key b) :
    score (T.batch A) g u = amount (fun i : Subtype A => T.keys A g i = u) := by
  classical
  let B (i : Fin m) := move (T.row i 1).key g = u
  have e : amount (fun i : Subtype A => T.keys A g i = u) =
      amount (fun i => A i ∧ B i) :=
    Nat.card_congr
      ⟨fun x => ⟨x.1.val,x.1.property,x.2⟩,
       fun y => ⟨⟨y.val,y.2.1⟩,y.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [e,score,batch,List.map_ofFn,Fin.sum_ofFn,amount_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (if B i then weight (A i) else 0) = _
  by_cases a : A i <;> simp [a,weight]

def pairs (T : Index m b) (A B : Fin m → Prop) (g : Maps b) :=
  ∃ e : Subtype A ≃ Subtype B, ∀ i, g ∈ T.arrows i.val (e i).val

theorem Law.matches (h : T.Law) {A B : Fin m → Prop} (a : ∀ i, A i → T.used i)
    (c : ∀ i, B i → T.used i) :
    Labels.Matches (T.batch A) (T.batch B) g ↔ T.pairs A B g := by
  have e : Labels.Matches (T.batch A) (T.batch B) g ↔
      Aligned (T.keys A g) (T.keys B 1) := by
    simp only [Labels.Matches,counts,count]
  rw [e,Aligned,pairs]
  apply exists_congr
  intro f
  apply forall_congr'
  intro x
  rw [keys,keys,move_one]
  exact h.equiv (a _ x.2) (c _ (f x).2)

end Index

end GIE.Lists
