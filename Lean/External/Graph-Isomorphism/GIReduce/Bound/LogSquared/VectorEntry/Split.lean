module

public import GIReduce.Bound.LogSquared.VectorEntry.Dispatch
public import GIReduce.Vector.Homogeneous.Quartic.Split.Wide
public import GIReduce.Bound.LogSquared.VectorEntry.Ordered

@[expose] public section

/-!
# One probe, all ordered comparisons and one synchronized return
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

variable (main : GI.CFSG) (inc : (vectors R e).Inclusion X)
    (aux : (fullAttachments R e).Inclusion X)

def split (fee : ℕ) : SplitCase R e X c l t fee 0 :=
  fun N A hn src hr path localMass z go hl hm y finish sound T => by
    let I := Fin T.b
    let S := T.system
    let base : I := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) T.many⟩
    have many : 2 ≤ Fintype.card I := by rw [Fintype.card_fin]; exact T.many
    have edge := A.wide_edge T base main.factors main.outer_estimates (Track.width_pos d e)
    let child : Child R e := ⟨_,_,_,_,_,N,A,hn,src,hr,path,localMass,y⟩
    let task (r : A.Relations S base) (a : I → I → N.Clipped) : FullAttachment R e :=
      ⟨child,I,many,S,T.primitive,base,path.extend edge,a,r.generators,r.short⟩
    have hs (r : A.Relations S base) (a : I → I → N.Clipped) :
        Label.Step (task r a).profile.label ((Track.family R e X).label z) := by
      rw [hl]
      exact edge.step
    exact Ordered.assemble A S base y go
      (cellFragment inc main.factors main.outer_estimates A S hn src path localMass z go hl y many)
      (fun r a => fullAttachPort aux z (task r a) (hs r a))
      (probeFragment main inc A S hn src path localMass z go hl many base) many hl hm
      (fun r a => fullAttachKind aux z (task r a) (hs r a)) fee finish sound

end GI.LogSquared.Wide.VectorEntry
end
