module

public import GITheory.Bound.Intersection.Pullback

@[expose] public section

/-!
# Recovering a transporter from its projected coset

Choose a successful lift of the representative and of every generator
times that representative. Differences generate the right source subgroup
once its kernel has been added. There is no homomorphism requirement on
the successful lifts.
-/

namespace GI.Abelian.Types

variable {G Q X : Type*} [Group G] [Group Q] (t : GeneratorCoset Q)
    (lift : Q → G) (s : List G)

def complete : GeneratorCoset G :=
  ⟨t.generators.map (fun q => lift (q*t.rep) * (lift t.rep)⁻¹) ++ s,lift t.rep⟩

theorem completion_length : (complete t lift s).generators.length = t.generators.length + s.length := by
  simp only [complete,List.length_append,List.length_map]

theorem completion (f : G →* Q) (r : RightAction G X) (x y : X)
    (ht : t.solutions = f '' {g | r.act x g = y})
    (hl : ∀ q ∈ t.solutions, f (lift q) = q ∧ r.act x (lift q) = y)
    (hs : listGroup s = r.stabilizer x ⊓ f.ker) :
    (complete t lift s).solutions = {g | r.act x g = y} := by
  obtain ⟨hr,he⟩ := hl t.rep (mem_rightSet_self _ _)
  have ht' : listGroup t.generators = (r.stabilizer x).map f := by
    rw [GeneratorCoset.solutions,r.transporter_eq _ _ he,project_coset] at ht
    exact ((rightSet_eq_iff _ _ _ _).mp ht).1
  let L : GI.Faithful.Lifts f (r.stabilizer x) := {
    pick q := lift (q*t.rep) * (lift t.rep)⁻¹
    inside q hq := by
      have hv := hl (q*t.rep) ((mul_mem_rightSet _ _ _).mpr (ht'.ge hq))
      rw [RightAction.mem_stabilizer,r.act_mul,hv.2,← he,r.act_inv]
    maps q hq := by
      have hv := hl (q*t.rep) ((mul_mem_rightSet _ _ _).mpr (ht'.ge hq))
      rw [map_mul,map_inv,hv.1,hr,mul_inv_cancel_right]
    kernel := s
    kernel_eq := hs }
  have h := L.generated t.generators ht'.le
  rw [ht',inf_eq_left.mpr (Subgroup.le_comap_map _ _)] at h
  rw [r.transporter_eq _ _ he,← h]
  rfl

end GI.Abelian.Types
