module

public import GIE.Tuples.Program
public import GIE.Records.Translate

@[expose] public section

/-! # Moving both right multipliers into the marked target -/

noncomputable section
namespace GIE.Tuples

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u k c : ℕ}

def forward (r : Perm (Fin c)) (g : Perm (Fin u)) : Perm (Key c k u) :=
  r.prodCongr (rename g).finsetCongr

def change (r : Perm (Fin c)) (g : Perm (Fin u)) (x : Raw c k u) : Raw c k u :=
  (r x.1,x.2.map (rename g))

theorem changed (r : Perm (Fin c)) (g : Perm (Fin u)) (Y : Data c k u) :
    contents (Y.map (Weighted.map (change r g))) =
      (contents Y).map (Weighted.map (forward r g)) := by
  rw [contents,contents,Weighted.map_map,Weighted.map_map]
  suffices h : (key ∘ change r g) = (forward r g ∘ (@key u k c)) by rw [h]
  funext x
  refine Prod.ext rfl ?_
  change (x.2.map (rename g)).toFinset = x.2.toFinset.map (rename g).toEmbedding
  ext s
  simp only [Finset.mem_map,List.mem_toFinset,List.mem_map,Equiv.coe_toEmbedding]

theorem cancel (r t : Perm (Fin c)) (g h : Perm (Fin u)) (x : Key c k u) :
    forward t h (action (r*t) (g*h) x) = action r g x := by
  rw [action,action,forward,mul_inv_rev,mul_inv_rev]
  apply Prod.ext
  · change t ((t⁻¹*r⁻¹) x.1) = r⁻¹ x.1
    simp
  · change (x.2.map (rename (h⁻¹*g⁻¹)).toEmbedding).map (rename h).toEmbedding =
      x.2.map (rename g⁻¹).toEmbedding
    rw [Finset.map_map]
    congr 1
    apply Function.Embedding.ext
    intro z
    change rename h (rename (h⁻¹*g⁻¹) z) = rename g⁻¹ z
    apply Subtype.ext
    simp [rename,Function.comp_def]

namespace Request

structure Coset where
  q : Request
  z : Perm (Fin q.v)
  letters : Perm (Fin q.u)
  markers : Perm (Fin q.c)

namespace Coset
variable (b : Coset)

def normalized : Request :=
  { b.q with Y := b.q.Y.map (Weighted.map (change b.markers b.letters)) }

def input := pair b.q.input (pair ((Codec.permutation _).put b.z)
  (pair ((Codec.permutation _).put b.letters) ((Codec.permutation _).put b.markers)))

def solutions := (fun a => b.q.D.embedding a * b.z) ''
  {a | carries (contents b.q.X) (contents b.q.Y)
    (action (b.q.μ a * b.markers) (b.q.ρ a * b.letters))}

theorem exact : b.normalized.solutions =
    {a | carries (contents b.q.X) (contents b.q.Y)
      (action (b.q.μ a * b.markers) (b.q.ρ a * b.letters))} := by
  ext a
  change carries (contents b.q.X) (contents (b.q.Y.map _)) (action (b.q.μ a) (b.q.ρ a)) ↔ _
  rw [changed]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro x
  rw [← cancel _ b.markers _ b.letters x,map_mass _ (forward _ _).injective]

def solve (S : CoprimeSolver) : Fiber b.solutions (b.q.v*b.q.v) :=
  ((b.normalized.solve S).ofEq b.exact).image b.q.D.embedding b.z

end Coset
end Request

end GIE.Tuples
