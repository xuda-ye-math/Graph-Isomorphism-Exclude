module

public import GIReduce.LogSquared.Positions.TreeDualPreserve

@[expose] public section

/-!
# Simultaneous local restrictions and their exact passive image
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
variable {I H P : Type} [Group H] [Group P] {b : ℕ}
    {G L : I → Type} [∀ i, Group (G i)] [∀ i, Group (L i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (L i) (T i) b) (f : ∀ i, H →* G i)

def gate := MonoidHom.pi fun i => (QuotientGroup.mk' (s i).K).comp (f i)

theorem gate_iff (x : H) : x ∈ (gate s f).ker ↔ ∀ i, f i x ∈ (s i).K := by
  rw [MonoidHom.mem_ker,funext_iff]
  exact forall_congr' fun i => QuotientGroup.eq_one_iff _

theorem gate_small [Finite I] : Small b (∀ i, G i ⧸ (s i).K) :=
  Small.pi (fun i => (s i).small)

def factorAt (i : I) : (gate s f).ker →* ∀ j, T i j :=
  (s i).factors (f i) (gate s f) (fun x hx => (gate_iff s f x).mp hx i)

def axisAt (a : Σ i, J i) : (gate s f).ker →* T a.1 a.2 :=
  (Pi.evalMonoidHom _ a.2).comp (factorAt s f a.1)

variable (q : H →* P)

def allPassive : (gate s f).ker →* P × (∀ i, L i) :=
  (q.prod (MonoidHom.pi fun i => (s i).passive.comp (f i))).comp (gate s f).ker.subtype

theorem passive_small [Finite I] (h : Small b P) : Small b (allPassive s f q).range :=
  (h.prod (Small.pi (fun i => (s i).light))).subgroup _

theorem passive_iff (x : (gate s f).ker) :
    x ∈ (allPassive s f q).ker ↔ q x.val = 1 ∧ ∀ i, (s i).passive (f i x.val) = 1 := by
  rw [MonoidHom.mem_ker,Prod.ext_iff,funext_iff]
  rfl

variable [Finite I] [∀ i, Fintype (J i)] [∀ i j, IsSimpleGroup (T i j)]
    [∀ i j, Group.IsPerfect (T i j)]

theorem factor_onto (hf : ∀ i, Surjective (f i)) (i : I) : Surjective (factorAt s f i) :=
  (s i).preserves _ _ _ (hf i) (gate_small s)

theorem axis_onto (hf : ∀ i, Surjective (f i)) (a : Σ i, J i) : Surjective (axisAt s f a) :=
  coord_surjective (factor_onto s f hf a.1) a.2

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

