module

public import GIMachine.Quartic.Aligned.Joined.Strict
public import GIMachine.Quartic.Aligned.Joined.Translate
public import GIMachine.Quartic.Aligned.Common.Mask

@[expose] public section

/-!
# A visible packet normalization for every paired coset

Take the second homogeneous projection, compute its independent
closure, and copy it to the two sides. This calculation is defined
for malformed paired replies too. On a valid reply it produces the
precise compressed state of the restart loop.
-/

noncomputable section

namespace GI.RAM.QuarticJoined

open Formula First First.Image GI.Faithful GI.Faithful.Linked

structure Layout where
  d : ℕ
  m : ℕ
  s : ℕ
  k : ℕ
  n : ℕ
  G : Type
  Q : Type
  [grp : Group G]
  [top : Group Q]
  x : Presented d m s k n G Q
  A : x.Side
  B : x.Side

attribute [instance] Layout.grp Layout.top

namespace Layout

variable (D : Layout)

abbrev t := D.s+D.n
abbrev size := D.t+D.t
abbrev Y := D.A.Product D.B
abbrev Coset := GeneratorCoset D.Y
abbrev C (z : D.Coset) := D.A.normalized D.B z
abbrev M := D.A.covers D.B
abbrev owner := fun j => (D.x.P.owner j).val

def seen (z : D.Coset) := z.project D.M.action

def total (z : D.Coset) :=
  (D.C z).presented.complete.map (D.C z).presented.permutation

def grow (z : D.Coset) : GeneratorCoset (Perm D.size) :=
  ⟨compressGenerators ((D.total z).map Diagonal.copy),D.M.action z.rep⟩

theorem grow_short (z : D.Coset) : (D.grow z).generators.length ≤ D.size^2 := by
  have h := compressGenerators_length (MonoidHom.id (Perm D.size)) Function.injective_id
    ((D.total z).map Diagonal.copy)
  simpa only [grow,Nat.card_fin,pow_two] using h

theorem grown (u : Perm D.n) (z : D.Coset) (h : z.solutions ⊆ D.A.equality D.B u) :
    D.seen (D.A.packet D.B u z h).value = D.grow z := by
  let C := D.C z
  let a := C.joined (D.A.common_left D.B z u h) (D.A.common_right D.B z)
  change GeneratorCoset.mk
    ((Tables.Fibers.compress D.M (C.presented.complete.map a)).map D.M.action)
    (D.M.action z.rep) = _
  erw [Tables.Fibers.compress_map,List.map_map,grow,total,List.map_map]
  rfl

theorem size_seen (z : D.Coset) :
    (D.seen z).generators.length = z.generators.length := List.length_map _

end Layout
end GI.RAM.QuarticJoined
