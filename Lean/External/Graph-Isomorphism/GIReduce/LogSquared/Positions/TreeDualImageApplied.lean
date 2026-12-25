module

public import GIReduce.LogSquared.Positions.TreeDualImagePrime

@[expose] public section

/-!
# The actual change supplies the image hypothesis on every comparison subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function
variable {I H P : Type} [Group H] [Group P] {r p : ℕ}
    {G L : I → Type} [∀ i, Group (G i)] [∀ i, Group (L i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (L i) (T i) (sectionBits r)) (f : ∀ i, H →* G i)

variable (q : H →* P)
local notation "U" => axisAt s f
local notation "R" => MonoidHom.ker (gate s f)

variable [∀ i, Fintype (J i)] {w : I → ℕ}
    (a : ∀ i, Account p r (w i) (s i))
local notation "Y" => leaders (axisAt s f)

variable [Fintype I]
    {X : I → Type} [∀ i, Group (X i)] (x : ∀ i, H →* X i)
    {z : I → ℕ} {g : ∀ i, X i →* G i} (d : ∀ i, Stripped (g i) p (z i))
local notation "N" => MonoidHom.ker (jointRead s f q)
local notation "D" => MonoidHom.ker (strippedRead s f q x d)

variable [Fintype ↥(leaders (axisAt s f))]
    (A : Named H I) {t : ℕ}
local notation "d₁" => retained s f a


def centralMass : ℕ := Nat.card ((N).map (QuotientGroup.mk' D))

variable (o : Outcome s f q a x d A t)
include o

theorem Outcome.layer :
    ImageLayer (jointRead s f q) (QuotientGroup.mk' D) p (centralMass s f q x d) :=
  image_layer _ D o.2.2.1 o.2.2.2.1 o.2.2.2.2.1 le_rfl

theorem Outcome.onComparison [Finite H] {B : Type} [Group B] (u : B →* R)
    (hu : Injective u) :
    ImageLayer ((jointRead s f q).comp u) ((QuotientGroup.mk' D).comp u)
      p (centralMass s f q x d) :=
  (Outcome.layer s f q a x d A o).restrict u hu

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

