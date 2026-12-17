import SmallPowerInequalities

namespace SmallPowerAllocation

open SmallPowerInequalities

noncomputable def contribution (a b e : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ)+2)^a * e^b + k*(e+1)^b

private theorem contribution_step (a b e : ℝ) (k : ℕ) :
    contribution a b e (k+1) - contribution a b e k = leafGain a b ((k : ℝ)+2) e := by
  simp only [contribution,leafGain,degreeLoss,Nat.cast_add,Nat.cast_one]
  rw [show (k : ℝ)+1+2 = k+2+1 by ring]
  ring

private theorem marginal_count {a b e : ℝ} (ha : a < 0) (he : 1 ≤ e) :
    StrictMono (fun k : ℕ => leafGain a b ((k : ℝ)+2) e) := by
  intro k l h
  have hcast : (k : ℝ) < l := by exact_mod_cast h
  have loss := degreeLoss_strictAnti ha
    (Set.mem_Ici.mpr (le_add_of_nonneg_left (Nat.cast_nonneg k)))
    (Set.mem_Ici.mpr (le_add_of_nonneg_left (Nat.cast_nonneg l))) (by linarith)
  unfold leafGain
  apply sub_lt_sub_left
  exact mul_lt_mul_of_pos_right loss (Real.rpow_pos_of_pos (by linarith) _)

private theorem swap_gain {a b e₁ e₂ : ℝ}
    (ha : a < 0) (hb : 0 < b) (hb1 : b < 1) (he₂ : 1 ≤ e₂) (hee : e₂ < e₁)
    {k l : ℕ} (hkl : k < l) :
    contribution a b e₁ k + contribution a b e₂ l <
      contribution a b e₁ l + contribution a b e₂ k := by
  induction l with
  | zero => omega
  | succ l ih =>
    have m := leafGain_strictMono_eccentricity ha hb hb1
      (le_add_of_nonneg_left (Nat.cast_nonneg l)) (show e₂ ∈ Set.Ici 1 from he₂)
      (show e₁ ∈ Set.Ici 1 from he₂.trans hee.le) hee
    rw [← contribution_step,← contribution_step] at m
    by_cases h : k = l
    · subst l
      linarith only [m]
    · have hi : k < l := by omega
      linarith only [m,ih hi]

private theorem transfer_gain_ordered {a b e₁ e₂ : ℝ}
    (ha : a < 0) (hb : 0 < b) (hb1 : b < 1) (he₂ : 1 ≤ e₂) (hee : e₂ ≤ e₁)
    {k l : ℕ} (hkl : l ≤ k) (hl : 0 < l) :
    contribution a b e₁ k + contribution a b e₂ l <
      contribution a b e₁ (k+1) + contribution a b e₂ (l-1) := by
  have t : l-1 < k := by omega
  have hk : (2 : ℝ) ≤ (k : ℝ)+2 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have mono := (leafGain_strictMono_eccentricity ha hb hb1 hk).monotoneOn he₂
    (he₂.trans hee) hee
  have strict := (marginal_count (b := b) ha he₂ t).trans_le mono
  dsimp only at strict
  rw [← contribution_step,← contribution_step,show l-1+1 = l by omega] at strict
  linarith only [strict]

private theorem either_transfer_gains {a b e₁ e₂ : ℝ}
    (ha : a < 0) (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    contribution a b e₁ k + contribution a b e₂ l <
        contribution a b e₁ (k+1) + contribution a b e₂ (l-1) ∨
    contribution a b e₁ k + contribution a b e₂ l <
        contribution a b e₁ (k-1) + contribution a b e₂ (l+1) := by
  have g₁ := marginal_count (b := b) ha he₁ (show k-1 < k by omega)
  have g₂ := marginal_count (b := b) ha he₂ (show l-1 < l by omega)
  dsimp only at g₁ g₂
  rw [← contribution_step,← contribution_step,show k-1+1 = k by omega] at g₁
  rw [← contribution_step,← contribution_step,show l-1+1 = l by omega] at g₂
  by_contra h
  push Not at h
  linarith only [g₁,g₂,h.1,h.2]

variable {m : ℕ}

noncomputable def score (a b : ℝ) (e : Fin m → ℝ) (k : Fin m → ℕ) : ℝ :=
  ∑ i, contribution a b (e i) (k i)

private def changeCounts (k : Fin m → ℕ) (i j : Fin m) (x y : ℕ) : Fin m → ℕ :=
  Function.update (Function.update k i x) j y

private theorem sum_changeCounts {R : Type*} [AddCommMonoid R] (f : Fin m → ℕ → R)
    (k : Fin m → ℕ) {i j : Fin m} (hne : i ≠ j) (x y : ℕ) :
    (∑ t, f t (changeCounts k i j x y t)) + f i (k i) + f j (k j) =
      (∑ t, f t (k t)) + f i x + f j y := by
  let r := (Finset.univ.erase j).erase i
  have ji : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
  have before : (∑ t ∈ r, f t (k t)) + f i (k i) + f j (k j) =
      ∑ t, f t (k t) := by
    rw [Finset.sum_erase_add _ _ ji,Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have onRest : (∑ t ∈ r, f t (changeCounts k i j x y t)) = ∑ t ∈ r, f t (k t) := by
    apply Finset.sum_congr rfl
    intro t ht
    have nt := Finset.mem_erase.mp ht
    have nt' := (Finset.mem_erase.mp nt.2).1
    simp [changeCounts,Function.update_of_ne nt.1,Function.update_of_ne nt']
  have after : (∑ t ∈ r, f t (changeCounts k i j x y t)) + f i x + f j y =
      ∑ t, f t (changeCounts k i j x y t) := by
    have hi : changeCounts k i j x y i = x := by simp [changeCounts,hne]
    have hj : changeCounts k i j x y j = y := by simp [changeCounts]
    have recombine : (∑ t ∈ r, f t (changeCounts k i j x y t)) +
        f i (changeCounts k i j x y i) + f j (changeCounts k i j x y j) =
        ∑ t, f t (changeCounts k i j x y t) := by
      rw [Finset.sum_erase_add _ _ ji,Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simpa only [hi,hj] using recombine
  rw [← before,← after,onRest]
  ac_rfl

private theorem changeCounts_cap {c : ℕ} (k : Fin m → ℕ) (hk : ∀ i, k i ≤ c)
    {x y : ℕ} (hx : x ≤ c) (hy : y ≤ c) (i j t : Fin m) : changeCounts k i j x y t ≤ c := by
  rcases eq_or_ne t j with rfl | htj
  · simpa [changeCounts] using hy
  rcases eq_or_ne t i with rfl | hti
  · simpa [changeCounts,Function.update_of_ne htj] using hx
  · simpa [changeCounts,Function.update_of_ne htj,Function.update_of_ne hti] using hk t

private theorem changeCounts_sum (k : Fin m → ℕ) {i j : Fin m} (hne : i ≠ j) {x y : ℕ}
    (balance : x+y = k i+k j) : ∑ t, changeCounts k i j x y t = ∑ t, k t := by
  have h := sum_changeCounts (fun _ t => t) k hne x y
  omega

private theorem score_change {a b : ℝ} (e : Fin m → ℝ) (k : Fin m → ℕ) {i j : Fin m}
    (hne : i ≠ j) {x y : ℕ} :
    score a b e (changeCounts k i j x y) - score a b e k =
      contribution a b (e i) x + contribution a b (e j) y -
        (contribution a b (e i) (k i) + contribution a b (e j) (k j)) := by
  have h := sum_changeCounts (fun i => contribution a b (e i)) k hne x y
  unfold score
  linarith only [h]

private def moment (k : Fin m → ℕ) := ∑ i, i.val * k i

private theorem changeCounts_moment (k : Fin m → ℕ) {i j : Fin m} (hij : i < j) {x y : ℕ}
    (balance : x+y = k i+k j) (forward : k i < x) :
    moment (changeCounts k i j x y) < moment k := by
  have h := sum_changeCounts (fun i x => i.val*x) k hij.ne x y
  change moment (changeCounts k i j x y) + i.val * k i + j.val * k j =
    moment k + i.val*x + j.val*y at h
  have order : (i.val : ℤ) < j.val := by exact_mod_cast hij
  have move : (k i : ℤ) < x := by exact_mod_cast forward
  have mass := congrArg (fun z : ℕ => (z : ℤ)) balance
  have equality := congrArg (fun z : ℕ => (z : ℤ)) h
  push_cast at mass equality
  have pos := mul_pos (sub_pos.mpr order) (sub_pos.mpr move)
  have linear := congrArg (fun z : ℤ => (j.val : ℤ)*z) mass
  exact_mod_cast (show (moment (changeCounts k i j x y) : ℤ) < moment k by
    nlinarith only [pos,linear,equality])

def canonical (c K : ℕ) (i : Fin m) : ℕ := min c (K - c*i.val)

theorem canonical_eq_of_packed {c : ℕ} (k : Fin m → ℕ) (hcap : ∀ i, k i ≤ c)
    (packed : ∀ ⦃i j⦄, i < j → k i = c ∨ k j = 0) :
    canonical c (∑ i, k i) = k := by
  induction m with
  | zero =>
    funext i
    exact i.elim0
  | succ m ih =>
    let rest (i : Fin m) := k i.succ
    have split : (∑ i, k i) = k 0 + ∑ i, rest i := Fin.sum_univ_succ _
    have top : k 0 = min c (∑ i, k i) := by
      by_cases full : k 0 = c
      · rw [split,full,min_eq_left (Nat.le_add_right _ _)]
      · have z : ∀ i, rest i = 0 := fun i => (packed (Fin.succ_pos i)).resolve_left full
        simp only [split,z,Finset.sum_const_zero,add_zero,min_eq_right (hcap 0)]
    have restSize : (∑ i, rest i) = (∑ i, k i)-c := by omega
    have restCan := ih rest (fun i => hcap i.succ)
      (fun _ _ h => packed (Fin.succ_lt_succ_iff.mpr h))
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [canonical] using top.symm
    · have h := congrFun restCan j
      rw [restSize] at h
      simpa only [canonical, Fin.val_succ, Nat.mul_succ, Nat.sub_sub, Nat.add_comm c] using h

theorem score_le_canonical {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hb1 : b < 1)
    {c : ℕ} (e : Fin m → ℝ) (he : ∀ i, 1 ≤ e i) (sorted : Antitone e)
    (k : Fin m → ℕ) (bounded : ∀ i, k i ≤ c) :
    score a b e k ≤ score a b e (canonical c (∑ i, k i)) := by
  generalize hm : moment k = z
  induction z using Nat.strong_induction_on generalizing k with
  | h z ih =>
    by_cases settled : ∀ ⦃i j⦄, i < j → k i = c ∨ k j = 0
    · rw [canonical_eq_of_packed k bounded settled]
    push Not at settled
    obtain ⟨i,j,hij,hi,hj⟩ := settled
    have reduce {x y : ℕ} (hx : x ≤ c) (hy : y ≤ c) (mass : x+y = k i+k j)
        (move : k i < x)
        (gain : contribution a b (e i) (k i) + contribution a b (e j) (k j) ≤
          contribution a b (e i) x + contribution a b (e j) y) :
        score a b e k ≤ score a b e (canonical c (∑ i, k i)) := by
      have earlier := changeCounts_moment k hij mass move
      rw [hm] at earlier
      have more := ih _ earlier _ (changeCounts_cap k bounded hx hy i j) rfl
      rw [changeCounts_sum k hij.ne mass] at more
      have diff := score_change (a := a) (b := b) e k hij.ne (x := x) (y := y)
      exact (show score a b e k ≤ score a b e (changeCounts k i j x y) by
        linarith only [diff,gain]).trans more
    have order := sorted hij.le
    by_cases counts : k i < k j
    · apply reduce (bounded j) (bounded i) (add_comm _ _) counts
      rcases lt_or_eq_of_le order with h | h
      · exact (swap_gain ha hb hb1 (he j) h counts).le
      · rw [h]
        exact (add_comm _ _).le
    · apply reduce (x := k i+1) (y := k j-1) (by have h := bounded i; omega)
        (by have h := bounded j; omega) (by omega) (by omega)
      exact (transfer_gain_ordered ha hb hb1 (he j) order (by omega) (by omega)).le

theorem equality_constraints {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hb1 : b < 1)
    {c : ℕ} (e : Fin m → ℝ) (he : ∀ i, 1 ≤ e i) (sorted : Antitone e)
    (k : Fin m → ℕ) (bounded : ∀ i, k i ≤ c)
    (eq : score a b e k = score a b e (canonical c (∑ i, k i))) :
    (∀ ⦃i j⦄, 0 < k i → k i < c → 0 < k j → k j < c → i = j) ∧
    (∀ ⦃i j⦄, e j < e i → k j ≤ k i) := by
  have maximal {i j : Fin m} (hne : i ≠ j) {x y : ℕ} (hx : x ≤ c) (hy : y ≤ c)
      (mass : x+y = k i+k j) :
      contribution a b (e i) x + contribution a b (e j) y ≤
        contribution a b (e i) (k i) + contribution a b (e j) (k j) := by
    have h := score_le_canonical ha hb hb1 e he sorted (changeCounts k i j x y)
      (changeCounts_cap k bounded hx hy i j)
    rw [changeCounts_sum k hne mass,← eq] at h
    have comp := score_change (a := a) (b := b) e k hne (x := x) (y := y)
    linarith only [h,comp]
  constructor
  · intro i j hi hip hj hjp
    by_contra hne
    rcases either_transfer_gains (b := b) ha (he i) (he j) hi hj with h | h
    · have no := maximal hne (x := k i+1) (y := k j-1) (by omega) (by omega) (by omega)
      linarith only [no,h]
    · have no := maximal hne (x := k i-1) (y := k j+1) (by omega) (by omega) (by omega)
      linarith only [no,h]
  · intro i j hij
    by_contra! h
    have hne : i ≠ j := fun q => lt_irrefl _ (q ▸ hij)
    exact (not_le_of_gt (swap_gain ha hb hb1 (he j) hij h))
      (maximal hne (bounded j) (bounded i) (add_comm _ _))

end SmallPowerAllocation
