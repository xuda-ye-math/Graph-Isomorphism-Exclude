module

public import GIReduce.Bound.LogSquared.Equations.Image

@[expose] public section

/-!
# Imposing a single row image on a transporter coset
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Tables
variable {G : Type} [Group G] {l s N : ℕ} (ρ : RightAction G (Fin l))
    (i j : Fin l)

def select (a : GeneratorCoset G) : Answer G :=
  ((Sift.orbitReps ρ i a.generators).find? fun g => decide (ρ.act i (g * a.rep) = j)).map
    fun z => ⟨Sift.stabilizerList ρ i a.generators,z * a.rep⟩

theorem select_exact (a : GeneratorCoset G) :
    (GeneratorCoset.interpret (select ρ i j a)).solutions =
      a.solutions ∩ {g | ρ.act i g = j} := by
  unfold select
  cases h : (Sift.orbitReps ρ i a.generators).find? (fun g => decide (ρ.act i (g*a.rep) = j)) with
  | none =>
    ext g
    refine iff_of_false id ?_
    rintro ⟨hg,he⟩
    obtain ⟨v,hv,heq⟩ := Sift.orbitReps_complete ρ i a.generators
      (show g * a.rep⁻¹ ∈ listGroup a.generators from hg)
    apply List.find?_eq_none.mp h v hv
    rw [decide_eq_true_eq,RightAction.act_mul,heq,← RightAction.act_mul,inv_mul_cancel_right]
    exact he
  | some z =>
    have hz := List.find?_some h
    rw [decide_eq_true_eq] at hz
    have ht := Sift.orbitReps_inside ρ i a.generators z (List.mem_of_find?_eq_some h)
    change RightSet (listGroup (Sift.stabilizerList ρ i a.generators)) (z*a.rep) =
      RightSet (listGroup a.generators) a.rep ∩ _
    rw [Sift.stabilizerList_correct,rightSet_eq_of_mem ((mul_mem_rightSet z a.rep _).mpr ht)]
    ext g
    rw [mem_rightSet,Subgroup.mem_inf,RightAction.mem_stabilizer,RightAction.act_mul,
      RightAction.act_eq_iff,inv_inv,hz,eq_comm (a := j)]
    rfl

theorem select_short (a b : GeneratorCoset G) (he : select ρ i j a = some b) :
    b.generators.length ≤ l * (2*a.generators.length) := by
  obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp he
  simpa only [Fintype.card_fin] using Sift.stabilizerList_length ρ i a.generators


end GI.LogSquared.Wide.Equations
end
