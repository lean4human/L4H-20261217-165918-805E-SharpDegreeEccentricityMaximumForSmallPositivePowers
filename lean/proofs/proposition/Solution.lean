-- trureturing-ref: 6c5b302f6e395a916d3c7247b8cac6692a4f570b
import Target
import SmallPowerFinish

open SmallPowerFinish

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n delta a b hn hd hcap ha hb hb1
  have nonempty := feasible_example hd hcap
  have construction := fun d (h : SmallPower.feasible n delta d) => realization h hd a b
  refine ⟨nonempty,construction,?_⟩
  intro T ht hdegree d df dmax
  obtain ⟨M,mt,md,mb⟩ := maximal_tree_exists a b ⟨T,ht,hdegree⟩
  obtain ⟨e,ef,em,es⟩ := maximizer_character hd ha hb hb1 mt md mb
  have upper : ∀ S : SimpleGraph (Fin n), S.IsTree → S.maxDegree = delta →
      SmallPower.index S a b ≤ SmallPower.score n delta d a b := by
    intro S hs hd'
    exact (mb S hs hd').trans (es.symm ▸ dmax e ef)
  refine ⟨upper T ht hdegree,?_⟩
  constructor
  · intro equal
    have Tbest : ∀ S : SimpleGraph (Fin n), S.IsTree → S.maxDegree = delta →
        SmallPower.index S a b ≤ SmallPower.index T a b := fun S hs hd' => equal.symm ▸ upper S hs hd'
    obtain ⟨e',he',hm',hs'⟩ := maximizer_character hd ha hb hb1 ht hdegree Tbest
    exact ⟨e',he',hs'.symm.trans equal,hm'⟩
  · rintro ⟨e',he',equal,hm'⟩
    exact (matches_score hm' he' hd a b).trans equal
