module

public import Isomorphism.LogSquared.ExplicitPair

@[expose] public section

/-!
# Preparing all three explicit requests for the same matcher
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit
open GI.Faithful GI.Vector.Homogeneous.Terminal
variable {v n d : ℕ} {c : Cover (Fin v)}

structure Prepared (q : Request c) where
  item : Tables.Input c.group
  visible : Visible c.project item
  short : ∀ i j z, item.cell i j = some z → z.generators.length ≤ (v+1)^2
  rows : item.rows ≤ q.rows+2
  exact : item.solutions = c.project ⁻¹' q.solutions

def prepare : (q : Request c) → Prepared q
  | .intersection a b => by
    refine ⟨lifted _ _ (pair_law a b),lifted_visible _ _ _,lifted_short _ _ _,le_rfl,?_⟩
    rw [lifted_exact,pair_exact]
    rfl
  | .table _ ρ u law =>
    ⟨lifted _ _ law,lifted_visible _ _ _,lifted_short _ _ _,Nat.le_add_right _ _,lifted_exact _ _ _⟩
  | .strings _ ρ a b => by
    have h : Compatible ρ (fun i j => projected c (cell c ρ a b i j)) := by
      rw [cell_exact]
      exact stringTable_compatible _ _ _
    refine ⟨lifted _ _ h,lifted_visible _ _ _,lifted_short _ _ _,Nat.le_add_right _ _,?_⟩
    rw [lifted_exact,cell_exact]
    exact Set.ext fun g => stringTable_iff ρ a b (c.project g)

variable (q : Request c)

theorem ready_correct (z : Reply c) (hz : (prepare q).item.Good v z) :
    Complete c q.solutions z :=
  ⟨hz.1.trans (prepare q).exact,fun a ha =>
    (hz.2 a ha).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)⟩

theorem generator_size (d : ℕ) : c.generators.length ≤ size d c q := by
  have h : c.generators.length ≤ (input d c q).length := by
    simp only [input,Codec.list,List.length_append,Codec.nat_length,List.length_map]
    omega
  unfold size
  omega

abbrev presentation (d : ℕ) (c : Cover (Fin v)) := Relabel.presentation d (numbered c)

theorem ready_size (d : ℕ) :
    (prepare q).item.measure (presentation d c) ≤ (size d c q+2)^Matching.packetPower 1 := by
  apply Matching.packet
  · exact le_max_left _ _
  · unfold size; omega
  · exact generator_size q d
  · rw [pow_one]
    apply (prepare q).rows.trans
    unfold size
    omega
  · exact (prepare q).short

end GI.LogSquared.Explicit
end
