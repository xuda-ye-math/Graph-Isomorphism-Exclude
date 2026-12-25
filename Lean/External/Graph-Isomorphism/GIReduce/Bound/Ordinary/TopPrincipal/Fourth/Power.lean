module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Chart
public import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Frame

@[expose] public section

/-!
# From projections of the tensor space to a coordinate chart

Equality of the readings recovers the fourth tensor by joint
injectivity. The tensor contraction theorem then supplies the
annihilator equality required by the scalar solver.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

structure Projection (N : Frame.{0,0} p P d) where
  count : ℕ
  small : count ≤ N.dimension^132
  labels : RightAction N.G (Fin count)
  W : Fin count → Type
  project : ∀ i, N.Fourth → W i
  joint : Function.Injective (fun v i => project i v)
  carry : ∀ i (g : N.G) (v w : N.Fourth), project i v = project i w →
    project (labels.act i g) (N.fourthAction.act g v) =
      project (labels.act i g) (N.fourthAction.act g w)

namespace Projection

variable (L : Projection N)

def chart : Chart N where
  count := L.count
  small := L.small
  labels := L.labels
  W := L.W
  read i := L.project i ∘ N.power
  transport := by
    intro i g v u h
    change L.project _ (N.power _) = L.project _ (N.power _)
    rw [← N.fourthAction_power,← N.fourthAction_power]
    exact L.carry _ _ _ _ h
  separate _ _ h := N.power_annihilator (L.joint (funext h))

theorem matching (x : N.VectorPair) :
    Matches L.labels (L.chart.entries x) =
      {g | N.fourthAction.act g (N.power x.source) = N.power x.target} := by
  ext g
  change g ∈ Matches L.labels (L.chart.entries x) ↔
    N.fourthAction.act g (N.power x.source) = N.power x.target
  rw [N.fourthAction_power]
  constructor
  · intro h
    apply L.joint
    funext i
    have ht := (h (L.labels.act i g⁻¹)).2
    rw [L.labels.inv_act] at ht
    exact ht
  exact fun h _ => ⟨rfl,congrArg (L.project _) h⟩

def linear {k : ℕ} (hk : k ≤ N.dimension^132) (a : RightAction N.G (Fin k))
    (W : Fin k → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module N.powerBase.K (W i)]
    (π : ∀ i, N.Fourth →ₗ[N.powerBase.K] W i)
    (hj : Function.Injective (fun v i => π i v))
    (ht : ∀ i (g : N.G) (v : N.Fourth), v ∈ LinearMap.ker (π i) →
      N.fourthAction.act g v ∈ LinearMap.ker (π (a.act i g))) : Projection N where
  count := k
  small := hk
  labels := a
  W := W
  project i := π i
  joint := hj
  carry := by
    intro i g v w h
    have he := ht i g (v-w) (by rw [LinearMap.mem_ker,map_sub,sub_eq_zero]; exact h)
    rw [LinearMap.mem_ker,map_sub,map_sub,sub_eq_zero] at he
    exact he

end Projection
end GI.Vector.Affine.Frame.Coordinate
