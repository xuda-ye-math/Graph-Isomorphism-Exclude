module

public import GIReduce.LogSquared.Positions.PrefixLaw
public import GIReduce.Position.Batches.Conjunction

@[expose] public section

/-!
# A left coset and its complement answer as one generator coset
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Prefix
variable {G I Q K : Type} [Group G] [Group K] [Group Q]
    (A : Named G I) (f : G →* Q)

variable (P : Check A K)

open GI.Tables.Subset Coupling

def rectangle (s : List G) (w : G) : Result K → Result (G × K)
  | none => none
  | some b => some ⟨productGenerators (s.map (MulAut.conj w)) b.generators,(w,b.rep)⟩

theorem rectangle_iff (s : List G) (w : G) (b : Result K) (g : G × K) :
    g ∈ answers (rectangle s w b) ↔ w⁻¹*g.1 ∈ listGroup s ∧ g.2 ∈ answers b := by
  cases b with
  | none =>
    exact iff_of_false (fun h => h) (fun h => h.2)
  | some b =>
    change g * (w,b.rep)⁻¹ ∈ listGroup (productGenerators
      (s.map (MulAut.conj w).toMonoidHom) b.generators) ↔ _
    rw [listGroup_product,listGroup_map,Subgroup.mem_prod]
    refine and_congr ?_ Iff.rfl
    change g.1*w⁻¹ ∈ (listGroup s).map (MulAut.conj w).toMonoidHom ↔ _
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨a,ha,he⟩
      rw [show w⁻¹*g.1 = a from ?_]
      · exact ha
      change w*a*w⁻¹ = g.1*w⁻¹ at he
      rw [← mul_right_cancel he,inv_mul_cancel_left]
    · intro h
      exact ⟨_,h,by change w*(w⁻¹*g.1)*w⁻¹ = _; rw [mul_inv_cancel_left]⟩

structure Data (K : Type) where
  frames : List A.Frame
  indices : List I
  letters : ∀ i, List (Letter A i)
  reps : A.Frame → Option I → List G
  gens : A.Frame → Option I → List G
  member : A.Frame → G → Bool
  reply : A.Frame → Option I → G → Result K

variable (D : Data A K) (N : ℕ)

structure Correct : Prop where
  frames : ∀ x, x ∈ D.frames ↔ A.length x ≤ N
  indices : ∀ i, i ∈ D.indices
  letters : ∀ i v, v ∈ D.letters i
  member : ∀ x g, D.member x g = true ↔ g ∈ locked A f x
  gens : ∀ x, A.length x ≤ N → ∀ i, listGroup (D.gens x i) = testRow A f x i
  cover : ∀ x, A.length x ≤ N → ∀ i g,
    ∃ w ∈ D.reps x i, w⁻¹*g ∈ testRow A f x i
  reply : ∀ x, A.length x ≤ N → ∀ i w, w ∈ D.reps x i → ∀ g : G × K,
    w⁻¹*g.1 ∈ testRow A f x i → (g.2 ∈ answers (D.reply x i w) ↔ P g x i)

def atom (x : A.Frame) (i : Option I) (w : G) :=
  rectangle (D.gens x i) w (D.reply x i w)

theorem atom_iff (hd : Correct A f P D N) {x : A.Frame} (hx : A.length x ≤ N)
    (i : Option I) {w : G} (hw : w ∈ D.reps x i) (g : G × K) :
    g ∈ answers (atom A D x i w) ↔ w⁻¹*g.1 ∈ testRow A f x i ∧ P g x i := by
  rw [atom,rectangle_iff,hd.gens x hx]
  exact and_congr_right (hd.reply x hx i w hw g)

end Prefix

end Mixed
end GI.LogSquared.Positions
end

