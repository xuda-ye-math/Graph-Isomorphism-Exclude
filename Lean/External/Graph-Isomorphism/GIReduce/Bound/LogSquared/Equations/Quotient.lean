module

public import GIReduce.Bound.LogSquared.Equations.Top

@[expose] public section

/-!
# Retaining the original conjugation source after factoring through the top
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

open GI.Vector.Source

section
variable {p l : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job N}
    {f : N.G →* Perm l} (t : x.Through f) {H : Type} [Group H]
    (O : GI.Vector.Source.Origin H N.action)

theorem realize {a : H} {b : N.G} (hr : Realizes H N.action O.A O.project a b) :
    Realizes H t.frame.action O.A O.project a (f.rangeRestrict b) := by
  intro u
  obtain ⟨v,hv,he⟩ := hr u
  refine ⟨v,hv,?_⟩
  change O.project v = N.action.act (t.lift (f.rangeRestrict b)) (O.project u)
  rw [(t.formula b).1,he]

def projected : GI.Vector.Source.Origin H t.frame.action where
  A := O.A
  project := O.project
  mul := O.mul
  onto := O.onto
  lift z := by
    obtain ⟨b,rfl⟩ := f.rangeRestrict_surjective z
    obtain ⟨a,h₁,h₂⟩ := O.lift b
    exact ⟨a,realize t O h₁,by erw [← map_inv f.rangeRestrict b]; exact realize t O h₂⟩

theorem inherits {s : ℕ} (h : Chief.FromCover N s) : Chief.FromCover t.frame s := by
  obtain ⟨n,hn,J,⟨O⟩⟩ := h
  exact ⟨n,hn,J,⟨projected t O⟩⟩

end

theorem top_source {q : Affine.Raw.Item F hd} (z : Request q k)
    (ht : F.Exact) (ho : q.task.topOnly F) :
    Chief.FromCover (z.through ht ho).frame (g.single hd).measure :=
  inherits _ (source q)


end GI.LogSquared.Wide.Equations
end
