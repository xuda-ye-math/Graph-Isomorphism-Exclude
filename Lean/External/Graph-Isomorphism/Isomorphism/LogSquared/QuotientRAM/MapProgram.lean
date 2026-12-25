module

public import Isomorphism.LogSquared.QuotientRAM.MapLift

@[expose] public section

/-! # A polynomial bit program for maps of explicit permutation quotients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Morphism

open GI.Quartic.Large.Linear.Jobs.Transport
variable {k : ℕ} {d : Cover (Fin k)} {c} (F : Morphism c d)

def request (y : d.group) (s : List d.group) :=
  (Codec.permutation k).put (d.group.subtype y) ++ (encode d s ++ F.input)

def output (y : d.group) (s : List d.group) :=
  encode c F.kernel ++ (encode d F.image ++
    ((Codec.permutation m).put (c.group.subtype (F.lift y)) ++ encode c (F.pull s)))

structure Query where
  m : ℕ
  k : ℕ
  c : Cover (Fin m)
  d : Cover (Fin k)
  F : Morphism c d
  y : d.group
  s : List d.group

theorem polynomial : CoreRAM.Polynomial (fun q : Query => q.F.request q.y q.s)
    (fun q => q.F.output q.y q.s) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  let f := fun i => (e i).F
  let y := fun i => (e i).y
  let s := fun i => (e i).s
  unfold request encode at h
  obtain ⟨hy,h'⟩ := Cursor.cut (fun i => Cursor.perm (e i).k)
    (x := fun i => (e i).d.group.subtype (y i)) h
  obtain ⟨hs,h''⟩ := Explicit.Wire.readList h'
  have a := parse f h''
  exact Word.append (kernel_list f a) (Word.append (image_list f a)
    (Word.append (point f a y hy) (pull_list f a s hs)))

/-- Images on the source generators specify the homomorphism. The
denominators enter both the sift and its answer. Neither a section nor
a membership oracle is part of the input. -/
theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m k : ℕ) (c : Cover (Fin m)) (d : Cover (Fin k))
      (F : Morphism c d) (y : d.group) (s : List d.group),
      listGroup F.kernel = F.map.ker.comap c.project ∧
      listGroup F.image = F.map.range.comap d.project ∧
      (d.project y ∈ F.map.range → F.map (c.project (F.lift y)) = d.project y) ∧
      ((∀ g ∈ s, d.project g ∈ F.map.range) →
        listGroup (F.pull s) = ((listGroup (s.map d.project)).comap F.map).comap c.project) ∧
      RunsIn p (F.request y s) (F.output y s) (((F.request y s).length+2)^b) := by
  obtain ⟨p,b,run⟩ := polynomial
  exact ⟨p,b,fun m k c d F y s =>
    ⟨F.kernel_exact,F.image_exact,F.lifted y,F.pulled s,run ⟨m,k,c,d,F,y,s⟩⟩⟩

end Morphism

end GI.LogSquared.QuotientChief
end
