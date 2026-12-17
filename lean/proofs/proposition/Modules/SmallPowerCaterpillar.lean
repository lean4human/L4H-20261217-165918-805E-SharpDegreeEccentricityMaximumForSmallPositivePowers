import SmallPowerAllocation
import SmallPowerTree
import D5.S3.Combinatorics.Graph.Eccentric.Poklukar.CaterpillarOptimum

open SimpleGraph
open SimpleGraph.Poklukar (dist_of_leaf eccentricity)
open Poklukar.Caterpillar
open Trureturing.OpenProblems.BinghamCaterpillarPs3Family (Vertex)
open scoped Classical

namespace SmallPowerCaterpillar

variable {D m : ℕ}

private theorem root_distance (k : Fin (D+1) → ℕ) (i j : Fin (D+1)) :
    (Graph k).dist (root k i) (root k j) = Nat.dist i.val j.val := by
  have inj : Function.Injective (spineHom k) := by
    intro p q e
    exact congrArg Sigma.fst e
  simpa [Nat.dist_eq_max_sub_min,spineHom] using
    OmegaMath.TreeGraft.tree_dist_of_pathHom (isTree k) (spineHom k) inj i j

private theorem endpoint_ecc (k : Fin (D+1) → ℕ) (h0 : k 0 = 0)
    (hD : k (Fin.last D) = 0) (v : Vertex (parts k)) :
    eccentricity (Graph k) v =
      max ((Graph k).dist v (root k 0)) ((Graph k).dist v (root k (Fin.last D))) := by
  unfold eccentricity
  apply TreeContact.eccent_toNat_eq_max_dist_of_diametral (isTree k)
  rw [root_distance,diameter k h0 hD]
  simp [Nat.dist]

private theorem root_ecc (k : Fin (D+1) → ℕ) (h0 : k 0 = 0)
    (hD : k (Fin.last D) = 0) (i : Fin (D+1)) :
    eccentricity (Graph k) (root k i) = spineEcc i := by
  rw [endpoint_ecc k h0 hD,root_distance,root_distance]
  simp [spineEcc,Nat.dist_zero_right,Nat.dist_eq_sub_of_le (Nat.le_of_lt_succ i.isLt)]

private theorem leaf_ecc (k : Fin (D+1) → ℕ) (h0 : k 0 = 0)
    (hD : k (Fin.last D) = 0) (i : Fin (D+1)) (j : Fin (k i)) :
    eccentricity (Graph k) (leaf k i j) = spineEcc i+1 := by
  have distinct (t : Fin (D+1)) : root k t ≠ leaf k i j := by
    intro h
    have h' := congrArg (fun p : Vertex (parts k) => p.2.val) h
    change 0 = j.val+1 at h'
    omega
  have distTo (t : Fin (D+1)) : (Graph k).dist (leaf k i j) (root k t) = 1 + Nat.dist i.val t.val := by
    rw [dist_of_leaf (isTree k).connected (adj_leaf_iff k i j) (distinct t),root_distance]
  rw [endpoint_ecc k h0 hD,distTo,distTo,Fin.val_zero,Fin.val_last,Nat.dist_zero_right,
    Nat.dist_eq_sub_of_le (Nat.le_of_lt_succ i.isLt),spineEcc]
  omega

private theorem index_fibers (k : Fin (D+1) → ℕ) (h0 : k 0 = 0)
    (hD : k (Fin.last D) = 0) (a b : ℝ) :
    SmallPowerTree.index (Graph k) a b =
      ∑ i : Fin (D+1), ((((pathGraph (D+1)).degree i : ℝ)+(k i : ℝ))^a *
        (spineEcc i : ℝ)^b + (k i : ℝ)*((spineEcc i : ℝ)+1)^b) := by
  unfold SmallPowerTree.index
  rw [Fintype.sum_sigma]
  change (∑ i : Fin (D+1), ∑ j : Fin (k i+1), SmallPowerTree.term (Graph k) a b ⟨i,j⟩) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  change SmallPowerTree.term (Graph k) a b (root k i) +
      (∑ j : Fin (k i), SmallPowerTree.term (Graph k) a b (leaf k i j)) = _
  have hr (f : Fintype ((Graph k).neighborSet (root k i))) :
      @SimpleGraph.degree _ (Graph k) (root k i) f = (pathGraph (D+1)).degree i + k i := by
    convert degree_root k i using 2
  have hl (j : Fin (k i)) (f : Fintype ((Graph k).neighborSet (leaf k i j))) :
      @SimpleGraph.degree _ (Graph k) (leaf k i j) f = 1 := by
    convert degree_leaf k i j using 2
  simp [SmallPowerTree.term,hr,hl,root_ecc k h0 hD,leaf_ecc k h0 hD,nsmul_eq_mul]

private theorem extended_score (k : Fin m → ℕ) (a b : ℝ) :
    SmallPowerTree.index (Graph (extend k)) a b = 2*((m : ℝ)+1)^b +
      SmallPowerAllocation.score a b (fun i => (spineEcc (internal i) : ℝ)) k := by
  rw [index_fibers _ (extend_zero k) (extend_last k),Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  have hlast : (Fin.last m).succ = Fin.last (m+1) := Fin.ext rfl
  have hint (i : Fin m) : i.castSucc.succ = internal i := Fin.ext rfl
  have degree (i : Fin m) :
      (pathGraph (m+2)).degree (internal i) = 2 :=
    path_degree_internal _ (by simp [internal]) (by simp [internal])
  have hzero : spineEcc (0 : Fin (m+2)) = m+1 := by simp [spineEcc]
  have hlastE : spineEcc (Fin.last (m+1)) = m+1 := by simp [spineEcc]
  simp only [hlast,hint,extend_zero,extend_last,extend_internal,
    path_degree_zero (Nat.succ_pos m),
    Nat.cast_zero,Nat.cast_one,Nat.cast_add,add_zero,Real.one_rpow,
    one_mul,hzero,hlastE,SmallPowerAllocation.score,SmallPowerAllocation.contribution]
  have lastDeg (f : Fintype ((pathGraph (m+1+1)).neighborSet (Fin.last m).succ)) :
      @SimpleGraph.degree _ (pathGraph (m+1+1)) (Fin.last m).succ f = 1 := by
    convert path_degree_last (Nat.succ_pos m) using 2
  have insideDeg (i : Fin m) (f : Fintype ((pathGraph (m+1+1)).neighborSet i.castSucc.succ)) :
      @SimpleGraph.degree _ (pathGraph (m+1+1)) i.castSucc.succ f = 2 := by
    convert degree i using 2
    exact hint i
  simp only [lastDeg,insideDeg,Nat.cast_one,Nat.cast_ofNat,zero_mul,add_zero,Real.one_rpow,one_mul]
  simp_rw [add_comm (2 : ℝ) (_ : ℝ)]
  ring

def rankEcc (m : ℕ) (i : Fin m) : ℕ := m+1-(i.val/2+1)

private theorem rank_eq (i : Fin m) :
    (rankEcc m i : ℚ) = rankedEcc (m+1) i := by
  have hi := i.isLt
  rw [rankEcc,rankedEcc,rankDepth,Nat.cast_sub (by omega : i.val/2+1 ≤ m+1)]
  congr 1
  exact_mod_cast (show i.val/2+1 = (i.val+2)/2 from by omega)

private theorem rank_pos (i : Fin m) : 1 ≤ rankEcc m i := by
  unfold rankEcc
  have hi := i.isLt
  omega

private theorem rank_antitone : Antitone (rankEcc m) := by
  intro i j h
  change i.val ≤ j.val at h
  dsimp [rankEcc]
  omega

theorem ranked_index (k : Fin m → ℕ) (a b : ℝ) :
    SmallPowerTree.index (Graph (extend k)) a b = 2*((m : ℝ)+1)^b +
      SmallPowerAllocation.score a b (fun i => (rankEcc m i : ℝ)) (k ∘ alternatingOrder m) := by
  rw [extended_score]
  congr 1
  unfold SmallPowerAllocation.score
  rw [← (alternatingOrder m).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  have e : spineEcc (internal (alternatingOrder m i)) = rankEcc m i := by
    exact_mod_cast ((spineEcc_alternating i).trans (rank_eq i).symm)
  rw [e]

theorem canonical_index (m c K : ℕ) (a b : ℝ) :
    SmallPowerTree.index (canonicalGraph m c K) a b = 2*((m : ℝ)+1)^b +
      SmallPowerAllocation.score a b (fun i => (rankEcc m i : ℝ))
        (SmallPowerAllocation.canonical c K) := by
  change _ = _ + SmallPowerAllocation.score a b (fun i => (rankEcc m i : ℝ))
    (fun i : Fin m => min c (K-c*i.val))
  simpa only [canonicalGraph,canonicalCounts,Function.comp_def,Equiv.symm_apply_apply,
    Poklukar.Allocation.canonical,SmallPowerAllocation.canonical] using
    ranked_index (canonicalCounts m c K) a b

theorem allocation_bound {a b : ℝ} {c K : ℕ} (ha : a < 0) (hb : 0 < b) (hb1 : b < 1)
    (k : Fin m → ℕ) (cap : ∀ i, k i ≤ c) (total : (∑ i, k i) = K) :
    SmallPowerTree.index (Graph (extend k)) a b ≤
      SmallPowerTree.index (canonicalGraph m c K) a b := by
  rw [ranked_index,canonical_index]
  apply add_le_add_right
  have h := SmallPowerAllocation.score_le_canonical ha hb hb1 (fun i => (rankEcc m i : ℝ))
    (fun i => Nat.one_le_cast.mpr (rank_pos i))
    (fun i j hij => Nat.cast_le.mpr (rank_antitone hij))
    (k ∘ alternatingOrder m) (fun i => cap _)
  have ht : (∑ i, (k ∘ alternatingOrder m) i) = K := ((alternatingOrder m).sum_comp k).trans total
  rw [ht] at h
  exact h

theorem allocation_eq_iso {a b : ℝ} {c K : ℕ} (ha : a < 0) (hb : 0 < b) (hb1 : b < 1)
    (k : Fin m → ℕ) (cap : ∀ i, k i ≤ c) (total : (∑ i, k i) = K)
    (h : SmallPowerTree.index (Graph (extend k)) a b =
      SmallPowerTree.index (canonicalGraph m c K) a b) :
    Nonempty (Graph (extend k) ≃g canonicalGraph m c K) := by
  by_cases positive : 0 < c
  · apply Poklukar.Classification.canonical_iso_of_score_eq positive cap total
    rw [inverseIndex_eq_ranked,inverseIndex_canonical_eq_rankedScore,add_right_inj]
    have htotal : (∑ i, (k ∘ alternatingOrder m) i) = K := ((alternatingOrder m).sum_comp k).trans total
    apply (Poklukar.Allocation.score_eq_canonical_iff
      (fun i => by rw [← rank_eq]; exact_mod_cast rank_pos i)
      (fun i j hij => by
        change rankedEcc (m+1) j ≤ rankedEcc (m+1) i
        rw [← rank_eq,← rank_eq]
        exact_mod_cast rank_antitone hij)
      (fun i => cap (alternatingOrder m i)) htotal).mpr
    rw [ranked_index,canonical_index,add_right_inj,← htotal] at h
    obtain ⟨hc,hr⟩ := SmallPowerAllocation.equality_constraints ha hb hb1
      (fun i => (rankEcc m i : ℝ)) (fun i => Nat.one_le_cast.mpr (rank_pos i))
      (fun i j hij => Nat.cast_le.mpr (rank_antitone hij))
      (k ∘ alternatingOrder m) (fun i => cap _) h
    refine ⟨hc,?_⟩
    intro i j hj
    apply hr
    change rankedEcc (m+1) j < rankedEcc (m+1) i at hj
    rw [← rank_eq,← rank_eq] at hj
    exact_mod_cast hj
  · have cz : c = 0 := by omega
    have hk : k = canonicalCounts m c K := by
      funext i
      have hi := cap i
      simp [canonicalCounts,Poklukar.Allocation.canonical,cz]
      omega
    subst k
    exact ⟨SimpleGraph.Iso.refl⟩

end SmallPowerCaterpillar
