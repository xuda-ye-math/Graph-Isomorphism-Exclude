module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Visit.Inherited
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Bounds

@[expose] public section

/-!
# An input-dependent unary bound for every recursive packet
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

open Local

def envelope (x : Prime.Job) :=
  x.B.p + x.N.n + (x.N.m + x.N.n * x.N.n) + x.N.degree + x.B.b +
    (x.N.R.ambient.length + x.B.b * x.B.b) + (x.N.R.actual.length + x.B.b * x.B.b)

theorem small {x : Prime.Job} (h : Valid x) (a : Task) (v : Visit x a) :
    (Address.mail a).length ≤ Mail.limit (envelope x) := by
  obtain ⟨y,e,rfl,_⟩ := reached h v
  rw [Address.code]
  obtain ⟨_,_,hd,hn,hc⟩ := inherited h.good v
  obtain ⟨ha,hg⟩ := lengths v
  change y.N.R.ambient.length ≤ x.N.R.ambient.length + y.B.b * y.B.b at ha
  change y.N.R.actual.length ≤ x.N.R.actual.length + y.B.b * y.B.b at hg
  rw [congrArg Prime.Base.b e] at ha hg
  change y.N.n ≤ x.N.n at hn
  change y.N.m ≤ x.N.m + x.N.n * x.N.n at hc
  change y.N.degree ≤ x.N.degree at hd
  apply Mail.bound
  · rw [e]; unfold envelope; omega
  · exact hn.trans (by unfold envelope; omega)
  · exact hc.trans (by unfold envelope; omega)
  · exact hd.trans (by unfold envelope; omega)
  · rw [e]; unfold envelope; omega
  · exact ha.trans (by unfold envelope; omega)
  · exact hg.trans (by unfold envelope; omega)

variable {α : Type} {Γ : Formula.Context α} {x : α → Prime.Job}

theorem capacity (h : Prime.Visible Γ x) : Num Γ (fun i => Mail.limit (envelope (x i))) :=
  let m := h.seen.m.add (h.seen.n.mul h.seen.n)
  let a := Atom.Probe.count (l := fun i => (x i).N.R.ambient) (f := fun i => (x i).amb) h.ambient
  let g := Atom.Probe.count (l := fun i => (x i).N.R.actual) (f := fun i => (x i).act) h.actual
  let u := h.width.mul h.width
  Mail.limit_num ((((((h.seen.prime.add h.seen.n).add m).add h.degree).add h.width).add
    (a.add u)).add (g.add u))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

