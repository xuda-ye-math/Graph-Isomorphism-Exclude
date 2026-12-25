module

public import GIMachine.First.Affine.Chart.Locate.Subgroup.Moved
public import GIMachine.First.Affine.Chart.Locate.Subgroup.Enlarge
public import GIMachine.First.Atom.Probe.Fix

@[expose] public section

/-!
# Maximal subgroups for alternating recognition

All lists are read in the prescribed order. The initial stabilizer and
its transversal use the same moved point, including repeated generators.
-/

namespace GI.RAM.First.Affine.Chart.Locate.Subgroup

open Formula Image Atom GI.Tables.Fixed.Recognition

theorem maximalComputer : MaximalComputer := by
  intro α Γ v _ s hs hn hg
  let x := fun a => (moved (v a).D (s a) (hs a)).val
  have hx := moved_num v s hs hn hg
  have ht := Probe.fix v s x hn hg hx
  have hl := Probe.orbit v s x hn hg hx
  exact Probe.short v _ hn (enlarge_word v s _ _ hn hg ht hl)

end GI.RAM.First.Affine.Chart.Locate.Subgroup
