module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Vector
public import GIReduce.Bound.LogSquared.Wide.Network
public import GIReduce.Bound.Enumeration.Ordinary.Source.Entries

@[expose] public section

/-!
# One homogeneous service for a comparison and a regular probe

The size bound uses the original degree and input measure. The
zero branch pays for checking the inputs and returning its coset.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

def size (j : Internal d) (e : ℕ) := (Cost.extent j e ^ 10)^39

/-- Both sorts of question enter with the same numerical bounds.
The final map changes only the type of the reply at the address. -/
abbrev Service (R : Frame j) (e : ℕ) (X : Tariff.Auxiliary.{i})
    (c : Rules) (l t work calls : ℕ) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v),
    N.Bounds (size j e) → GI.Vector.Source.Sourced N.action (size j e) →
    A.roots.length ≤ (size j e)^12 →
    Track.Reaches R e A.profile → A.profile.mass ≤ 2 * R.maxLog →
    ∀ (z : (Track.family R e X).Node) (go : Track.Respond R e X c l t z),
      (Track.family R e X).label z = A.profile.label →
      (Track.family R e X).mass z = A.profile.mass →
      ∀ (y : N.VectorPair) (finish : N.Raw → (Track.family R e X).Reply z),
        (∀ a, y.Good a → (Track.family R e X).Good z (finish a)) →
        Wide.Action go work calls


variable (z : (Track.family R e X).Node) (go : Track.Respond R e X c l t z)

variable (fee : ℕ) (hf : fee ≤ work)

def done (a : (Track.family R e X).Reply z) (ha : (Track.family R e X).Good z a) :
    Wide.Action go work calls where
  body := .charge fee (.done a)
  visits _ := []
  valid _ _ _ := ha
  localCost _ := by simpa only [Query.localCost,Nat.add_zero,List.map_nil,List.sum_nil] using hf
  requests _ := Nat.zero_le _
  balanced _ := (Track.family R e X).terminal z

def solve (V : Service R e X c l t work calls) (N : GI.Vector.Affine.Frame.{0,0} p P d)
    (A : Relative N u w v) (hn : N.Bounds (size j e))
    (src : GI.Vector.Source.Sourced N.action (size j e)) (hr : A.roots.length ≤ (size j e)^12) (path : Track.Reaches R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (hl : (Track.family R e X).label z = A.profile.label)
    (hm : (Track.family R e X).mass z = A.profile.mass)
    (x y : N.V) (finish : N.Raw → (Track.family R e X).Reply z)
    (sound : ∀ a, answers a = A.denote ⁻¹' {g | A.linear.act g x = y} →
      Tables.Compact (Fintype.card P) a → (Track.family R e X).Good z (finish a)) :
    Wide.Action go work calls := by
  let _ := N.coords.decEq
  by_cases h : x = 0 ∨ y = 0
  · let c := Quartic.Transport.zeroPair N x y
    exact done z go fee hf (finish c.data)
      (sound _ ((Quartic.Transport.zero_exact x y h).trans (A.solution x y).symm) (Quartic.Transport.short (N := N) c.short))
  · exact V N A hn src hr path localMass z go hl hm
      ⟨x,y,fun hx => h (.inl hx),fun hy => h (.inr hy)⟩ finish
      (fun a ha => sound a (ha.1.trans (A.solution x y).symm) (Quartic.Transport.short (N := N) ha.2))


end GI.LogSquared.Wide.VectorEntry
end
