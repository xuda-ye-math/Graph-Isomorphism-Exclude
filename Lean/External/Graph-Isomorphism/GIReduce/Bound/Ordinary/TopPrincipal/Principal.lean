module

public import GIReduce.Bound.Ordinary.TopPrincipal.Substitute
public import GIReduce.Bound.Ordinary.TopPrincipal.Charge

@[expose] public section

/-!
# Principal transport over an available top

Compose the strict restrictions before constructing the row table.
The homogeneous service is used only on the last restricted frame.
One ordinary table call then recovers the full vector transporter
on the original group, including the kernel of its linear action.
-/

namespace GI.Faithful.Ordinary.TopPrincipal

open GI.Bound GI.Tables Elementary

variable {d p a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d}
    {F : Frame j} {hd : 5 ≤ d} {c : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support c r Available.extent j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
    (R : ℕ) (A : Leaf F c N a R) (x : N.VectorPair)

def principal : Query (fun u : F.Request c => u.val.Reply) N.Raw :=
  let t := N.chain h R hs x.positive
  let C := t.result.last
  .charge (t.charge + C.gridCharge (j.single hd).measure) <|
    (collect A C t.result.packed x).bind fun M =>
      (finish hg hz ht H T C M).bind fun z => .done z.data

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem principal_good (hT : T.Correct) (hp : T.Priced)
    (hA : ∀ C B y, (∀ u ∈ (A C B y).requests f, u.val.Good (f u)) →
      y.Good ((A C B y).run f))
    (hf : ∀ u ∈ (principal hg hz ht H T h hs R A x).requests f, u.val.Good (f u)) :
    x.Good ((principal hg hz ht H T h hs R A x).run f) := by
  let t := N.chain h R hs x.positive
  let C := t.result.last
  simp only [principal,Query.requests,Query.requests_bind,List.append_nil] at hf
  have hm := collect_good A C t.result.packed x f hA
    (fun u hu => hf u (List.mem_append_left _ hu))
  simp only [principal,Query.run,Query.run_bind]
  exact finish_good hg hz ht H T C _ f hT hp hs x hm
    (fun u hu => hf u (List.mem_append_right _ hu))

theorem principal_short (z : GeneratorCoset N.G)
    (he : (principal hg hz ht H T h hs R A x).run f = some z) :
    z.generators.length ≤ Nat.card P * Nat.card P := by
  let t := N.chain h R hs x.positive
  let C := t.result.last
  let M := (collect A C t.result.packed x).run f
  simp only [principal,Query.run,Query.run_bind] at he
  exact ((finish hg hz ht H T C M).run f).short z he

end GI.Faithful.Ordinary.TopPrincipal
