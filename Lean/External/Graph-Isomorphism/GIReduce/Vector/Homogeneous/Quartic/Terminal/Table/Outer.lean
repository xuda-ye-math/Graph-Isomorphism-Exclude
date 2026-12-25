module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.OrbitPrice
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Row.Rates.Result
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Promote

@[expose] public section

/-!
# Converting the computed hierarchy to the common table provider

The internal request presentation is chosen at a bounded label.
Each exported request has a single block, a trivial auxiliary group
and compressed operands. Local work and request counts have uniform
external majorants while the exponent for an individual request is
independent of the degree.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {d e b : ℕ} {r : Rates} (M : Service d r e b)

def bounded : BoundedProvider (rates r.operation (outer r e b) d) d := by
  intro G L _ _ k s n R μ t hd hk hsmall hg hv hn
  let q := program M R t hd hk hg hv
  let q' : Dialogue d (rates r.operation (outer r e b) d) n G k (Answer G) := Translate.apply q
  have ho : OnlyPairs q := program_ordinary M R t hd hk hg hv
  have hs : Safe μ q := program_safe M R t hd hk hg hv
  have hp : Singles q' := Translate.singles q ho
  have he : Terminal.Sound (fun w => Projected s μ w.val) q' (t.Good s) := by
    intro f hf
    unfold q' Translate.apply
    rw [Query.run_substitute]
    exact program_correct M R t hd hk hg hv _ (Translate.exact q f (by omega) ho hs hf)
  exact ⟨Compress.apply R t q',Compress.valid R t q' hp he,
    within r.operation (outer r e b) (R := R) (t := t) q' hd hn hp
      (fun f => Translate.within q f (program_cost M R t hd hk hg hv _ hsmall)),
    Compress.single R t q' hp⟩

def general : MatchProvider (rates r.operation (outer r e b) d) d := promote (bounded M)

end GI.Vector.Homogeneous.Terminal.Row
