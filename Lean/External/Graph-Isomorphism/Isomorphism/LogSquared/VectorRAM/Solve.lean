module

public import Isomorphism.LogSquared.VectorRAM.Dispatch

@[expose] public section

/-! # Both zero and nonzero input pairs on the same vector channel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Motion
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000


open VectorEntry
open Jobs.VectorRAM
open GI.LogSquared.CoreRAM (Packet)

open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
variable {h : Host e} {E : Test e} {work calls fee : ℕ}
    {V : Service h.x.F e h.extra h.c h.w h.u work calls}
    {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]

theorem solved (ok : Runs (h := h) V E) (hf : fee ≤ work)
    (z : h.extra.Job) (N : GI.Vector.Affine.Frame.{0,0} p P h.x.d) (A : Relative N u w v)
    (hn : N.Bounds (VectorEntry.size h.x.j e))
    (src : GI.Vector.Source.Sourced N.action (VectorEntry.size h.x.j e))
    (hr : A.roots.length ≤ (VectorEntry.size h.x.j e)^12)
    (path : Track.Reaches h.x.F e A.profile) (localMass : A.profile.mass ≤ 2 * h.x.F.maxLog)
    (hl : h.tree.label (.inr z) = A.profile.label)
    (hm : h.tree.mass (.inr z) = A.profile.mass)
    (x y : N.V) (finish : N.Raw → h.extra.Reply z)
    (sound : ∀ a, answers a = A.denote ⁻¹' {g | A.linear.act g x = y} →
      Tables.Compact (Fintype.card P) a → h.extra.Good z (finish a))
    (ord : N.points.Nodup)
    (inp : (atJob z).word = (GI.LogSquared.CoreRAM.query h.x.j A x y).word)
    (out : ∀ a, (atJob z).output (finish a) = Jobs.vectorReply N a) :
    h.Writes (rule E h) z
      (VectorEntry.solve (.inr z) (h.P.recall (.inr z)) fee hf V N A hn src hr path
        localMass hl hm x y finish sound) := by
  dsimp only [VectorEntry.solve]
  split
  · rename_i hz
    refine ⟨[],Local.Record.nil,_,inp,?_⟩
    change Route E h _ [] ((atJob z).output (finish (Quartic.Transport.zeroPair N x y).data))
    rw [out]
    exact .zero _ hz
  · rename_i nz
    let y' : N.VectorPair := ⟨x,y,fun h => nz (.inl h),fun h => nz (.inr h)⟩
    let job : VectorEntry.Child h.x.F e := ⟨p,P,u,w,v,N,A,hn,src,hr,path,localMass,y'⟩
    exact ok z ⟨job,hl,hm,finish,fun a ha => sound a (ha.1.trans (A.solution x y).symm)
      (Quartic.Transport.short (N := N) ha.2),inp,out,ord⟩

end GI.LogSquared.Wide.Wire.Payload.Motion
end
