module

public import GIE.Backend.Tables

@[expose] public section

/-! # Two-sided change of coordinates for a transporter cell -/

namespace GIE.Cells

open GI GI.FiniteAlgebra.Transport

variable {G H : Type} [Group G] [Group H] (f : H →* G) (a b : G)

def shift (z : GeneratorCoset H) : GeneratorCoset G :=
  ⟨z.generators.map (fun g => a⁻¹ * f g * a), a⁻¹ * f z.rep * b⟩

theorem shift_equiv :
    shift f a b = Fiber.place ((MulAut.conj a⁻¹).toMonoidHom.comp f) (a⁻¹ * b) := by
  ext z
  simp [shift,Fiber.place,mul_assoc]

theorem shift_answers (r : Option (GeneratorCoset H)) :
    answers (r.map (shift f a b)) = (fun g => a⁻¹ * f g * b) '' answers r := by
  rw [shift_equiv,Fiber.place_map]
  simp [mul_assoc]

theorem shift_mem (r : Option (GeneratorCoset H)) (g : G) :
    g ∈ answers (r.map (shift f a b)) ↔ ∃ h ∈ answers r, f h = a * g * b⁻¹ := by
  rw [shift_answers]
  exact exists_congr fun _ => and_congr_right fun _ => by
    rw [← eq_mul_inv_iff_mul_eq,inv_mul_eq_iff_eq_mul,mul_assoc]

theorem shift_rectangle {a' b' : G} (x y z : H) :
    (a⁻¹ * f x * b) * (a'⁻¹ * f y * b)⁻¹ * (a'⁻¹ * f z * b') =
    a⁻¹ * f (x*y⁻¹*z) * b' := by
  rw [map_mul,map_mul,map_inv]
  group

theorem shift_project {K : Type} [Group K] (e : G →* K) (r : Option (GeneratorCoset H)) :
    (r.map (shift f a b)).map (GeneratorCoset.project e) =
      (r.map (GeneratorCoset.project (e.comp f))).map
        (shift (MonoidHom.id K) (e a) (e b)) := by
  cases r with
  | none => rfl
  | some z =>
    simp only [Option.map_some,GeneratorCoset.project,shift,List.map_map,
      Function.comp_def,map_mul,map_inv,MonoidHom.id_apply,MonoidHom.comp_apply]

end GIE.Cells
