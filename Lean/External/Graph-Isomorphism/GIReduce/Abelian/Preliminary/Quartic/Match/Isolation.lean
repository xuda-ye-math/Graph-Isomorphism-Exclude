module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Motion

@[expose] public section

/-!
# Isolating one class of coupled rows

A masked lift isolates a class of the expanded source. On the second
source one can keep a single row. Both constructions are stated in
the original kernel, before passing to permutation groups.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Match

open Subgroup Function Direct

variable {G Q I : Type} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}

def Coupled (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (E : ∀ i, Subgroup (K i))
    (A : Subgroup G) (j i : I) : Prop :=
  ∀ x : π.ker, x.val ∈ A →
    (e x j ∈ centralizer (E j : Set (K j)) ↔ e x i ∈ centralizer (E i : Set (K i)))

def Isolated (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (E : ∀ i, Subgroup (K i))
    (A : Subgroup G) : Prop :=
  ∀ i (x : π.ker), x.val ∈ A → ∃ y : π.ker, y.val ∈ A ∧
    e (x*y⁻¹) i ∈ centralizer (E i : Set (K i)) ∧
    ∀ j, ¬ Coupled π e E A j i → e y j ∈ centralizer (E j : Set (K j))

theorem isolate_second {B : Subgroup G} (hb : Independent π e B) :
    Isolated π e E B := by
  classical
  intro i x hx
  let y := e.symm (Pi.mulSingle i (e x i))
  have hi : e y i = e x i := by simp [y]
  have hj : ∀ j, j ≠ i → e y j = 1 := fun j h => by simp [y,Pi.mulSingle_eq_of_ne h]
  refine ⟨y,hb y (fun j => ?_),?_,?_⟩
  · by_cases h : j = i
    · exact ⟨x,hx,h ▸ hi.symm⟩
    exact ⟨1,one_mem _,by rw [map_one,Pi.one_apply,hj j h]⟩
  · rw [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,hi,mul_inv_cancel]
    exact one_mem _
  intro j h
  have hne : j ≠ i := fun r => h (r ▸ fun _ _ => Iff.rfl)
  rw [hj j hne]
  exact one_mem _

variable [∀ i, Finite (K i)] [∀ i, (E i).Normal] (A : Subgroup G)
    (m : Moves π e) (ha : ∀ i, Heavy.Accept (E i))

theorem coupled_of_block {j i : I}
    (hb : blocks E (coordinate π e A) j = blocks E (coordinate π e A) i) :
    Coupled π e E (expansion π e A E m ha) j i := by
  intro x hx
  obtain ⟨d,hd⟩ := (expanded_kernel π e A E x).mp hx i
  rw [← central_iff,← central_iff,← hd j hb,← hd i rfl]
  exact show d ∈ blocks E (coordinate π e A) j ↔
    d ∈ blocks E (coordinate π e A) i from by rw [hb]

theorem isolate_first : Isolated π e E (expansion π e A E m ha) := by
  classical
  intro i x hx
  let b : I → I → Bool := fun r s =>
    decide (blocks E (coordinate π e A) s = blocks E (coordinate π e A) r)
  have hb : Identifies π e A E b := fun _ _ => decide_eq_true_iff
  obtain ⟨d,hd⟩ := (expanded_kernel π e A E x).mp hx i
  refine ⟨mask π e b i d.val,(expanded_kernel π e A E _).mpr
    (mask_source π e A E b hb i d.val d.property),?_,?_⟩
  · rw [← central_iff,map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,mask_apply,
      ite_eq_left ((hb i i).mpr rfl),map_mul,map_inv,mul_inv_eq_one]
    exact (hd i rfl).symm
  intro j h
  rw [mask_apply,ite_eq_right (fun h' => h (coupled_of_block A m ha ((hb i j).mp h')))]
  exact one_mem _

end GI.Abelian.Preliminary.Match
