module

public import GITheory.Abelian.Types.Denominator
public import GIReduce.Abelian.Types.Numbered

@[expose] public section

/-!
# Computing all denominator generators from one kernel list

The label action is transitive, so one local kernel determines the rest
by the existing alignments. The total number of inserted generators is
at most the number of labels times the length of that one list.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
variable (a : Labels N s) (k : List (listGroup s))

def transfer (b : Labels N s) : List (listGroup s) :=
  k.map (MulAut.conjNormal (align N s hs hn a b)⁻¹)

theorem transfer_length (b : Labels N s) : (transfer N s hs hn a k b).length = k.length :=
  List.length_map _

theorem transfer_eq (hk : listGroup k = (component a).left.ker) (b : Labels N s) :
    listGroup (transfer N s hs hn a k b) = (component b).left.ker := by
  let e : MulAut (listGroup s) := MulAut.conjNormal (align N s hs hn a b)⁻¹
  change listGroup (k.map e.toMonoidHom) = _
  rw [listGroup_map,hk]
  have he (g : listGroup s) : g ∈ (component a).left.ker ↔ e g ∈ (component b).left.ker := by
    have h := image_conjugate a (align N s hs hn a b) g
    rwa [align_spec N s hs hn a b] at h
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact (he g).mp hg
  · intro g hg
    obtain ⟨x,rfl⟩ := e.surjective g
    exact ⟨x,(he x).mpr hg,rfl⟩

variable {Q : Type} [Group Q] (D : Projection (listGroup s) Q)

def denominator : List (D.synchronized N.action) := by
  let _ := labelEq N s
  exact D.denominator N.action (roster N s hs hn) (transfer N s hs hn a k)

theorem denominator_length :
    (denominator N s hs hn a k D).length ≤ (roster N s hs hn).length * k.length := by
  let _ := labelEq N s
  exact D.denominator_length N.action (roster N s hs hn) (transfer N s hs hn a k)
    _ fun b => (transfer_length N s hs hn a k b).le

theorem denominator_eq (hk : listGroup k = (component a).left.ker) :
    let _ := labelType N s hs hn
    listGroup (denominator N s hs hn a k D) = (D.denote N.action).ker := by
  let _ := labelType N s hs hn
  let _ := labelEq N s
  exact D.denominator_eq N.action (roster N s hs hn) (transfer N s hs hn a k)
    (roster_full N s hs hn) (transfer_eq N s hs hn a k hk)

end GI.Vector.Affine.Frame.Types
