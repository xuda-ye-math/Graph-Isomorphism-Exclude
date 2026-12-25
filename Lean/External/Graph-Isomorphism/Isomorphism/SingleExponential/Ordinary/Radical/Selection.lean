module

public import Isomorphism.SingleExponential.Ordinary.Radical.Marker
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Section

@[expose] public section

/-!
# Returning the same ordered kernel generators at any sufficient cap

A complete conjugacy orbit has one representative per point. Breadth
first searches with two sufficient caps therefore agree as lists, even
when the larger cap is unavailable to the machine. The kernel uses the
original input domain as the last part of its base.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split
open GI.RAM.First.Quartic.Inflation.Affine.Height

open GI.RAM.First.Affine.Chart

namespace Section

variable (u : Section)

abbrev frame : Frame := ⟨u.v,u.L,u.π,u.onto,u.s,u.full,u.t,u.ker,u.a⟩

abbrev adjusted : Section where
  v := u.v
  L := u.L
  π := u.π
  onto := u.onto
  d := u.d
  s := u.s
  full := u.full
  t := u.t
  ker := u.ker
  a := u.frame.input.marked u.simple u.perfect
  simple := (u.frame.input.valid u.simple u.perfect).1
  perfect := u.frame.input.marked_perfect u.simple u.perfect
  bounded := u.frame.input.marked_bounded u.simple u.perfect u.bounded

abbrev sifted (l : List u.v.G) :=
  u.v.D.reduce (u.v.D.ρ.kernelList u.σ u.v.D.points u.points l)

theorem number_eq : Fintype.card u.Y = u.rows.length :=
  (Fintype.card_congr u.roster.number).trans (Fintype.card_fin _)

theorem bound : u.rows.length ≤ u.cap :=
  (Atoms.complete u.v.D u.π u.onto u.s u.t u.ker u.a u.simple u.perfect u.bounded).1

theorem rows_eq {k : ℕ} (hk : u.rows.length ≤ k) :
    Sift.stages u.σ u.x u.s k = u.rows := by
  have hw := (Sift.orbitReps_length u.σ u.x u.s).trans u.number_eq.le
  exact (Sift.stages_eq_orbitReps _ _ _ (hw.trans hk)).trans
    ((Sift.stages_eq_orbitReps _ _ _ (hw.trans u.bound)).symm.trans u.stages_eq)

end Section

namespace Visible

variable {α : Type} {Γ : Context α} {u : α → Section}
    (h : Visible Γ (fun i => (u i).frame))

include h

theorem adjusted : Visible Γ (fun i => (u i).adjusted.frame) :=
  ⟨h.degree,h.roots,h.lower,h.marked (fun i => (u i).simple) (fun i => (u i).perfect)⟩

theorem same :
    Seed.Matches Γ (fun i => (u i).σ) (fun i => (u i).x) (fun i => (u i).v.act) := by
  intro β Δ e r he g z hg hz
  have hn := h.degree.pull e r he
  have ht : PermList Δ (fun j => (u (e j)).t.map (u (e j)).v.act) :=
    Word.pull h.lower e r he
  have ha : Scan.Table Δ (fun j => (u (e j)).v.act (u (e j)).a) := Word.pull h.seed e r he
  have left := ((hg.inv hn).mul ha hn).mul hg hn
  have right := ((hz.inv hn).mul ha hn).mul hz hn
  apply (ht.member (left.mul (right.inv hn) hn) hn).congr
  intro j
  apply congrArg bit
  apply propext
  rw [← (u (e j)).compare (g j) (z j)]
  simp only [map_mul,map_inv]

theorem at_cap {k : α → ℕ} (hk : Num Γ k) (hb : ∀ i, (u i).rows.length ≤ k i) :
    Given Γ (v := fun i => (u i).v) (fun i => (u i).roster) := by
  refine ⟨h.degree,?_,h.same⟩
  have hs := Seed.stages (X := fun i => (u i).Y) (fun i => (u i).σ) (fun i => (u i).x)
    (fun i => (u i).v.act) (fun i => (u i).s) h.degree hk h.roots
    (fun i => ((congrArg List.length ((u i).rows_eq (hb i))).le.trans (hb i))) h.same
  exact Word.congr hs (fun i => congrArg
    (fun l => (Codec.permutation _).list.put (l.map (u i).v.act)) ((u i).rows_eq (hb i)))

end Visible

theorem Given.sifted {α : Type} {Γ : Context α} {u : α → Section}
    (h : Given Γ (v := fun i => (u i).v) (fun i => (u i).roster))
    (l : ∀ i, List (u i).v.G) (hl : PermList Γ (fun i => (l i).map (u i).v.act)) :
    PermList Γ (fun i => ((u i).sifted (l i)).map (u i).v.act) := by
  have raw := h.kernel l hl
  apply Atom.Pointwise.reduced (fun i => (u i).v) (fun i =>
    (u i).v.D.ρ.kernelList (u i).σ (u i).v.D.points (u i).points (l i)) h.degree
  apply Word.congr raw
  intro i
  change (Codec.permutation _).list.put (((u i).v.D.ρ.kernelList (u i).σ
    (u i).v.D.points ((u i).rows.map ((u i).σ.act (u i).x)) (l i)).map (u i).v.act) = _
  rw [(u i).order]

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit
