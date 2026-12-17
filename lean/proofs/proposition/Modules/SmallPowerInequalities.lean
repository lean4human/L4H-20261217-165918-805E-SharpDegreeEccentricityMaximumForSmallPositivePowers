import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace SmallPowerInequalities

open Set

private theorem increment_mvt {x b : ℝ} (hx : 0 < x) :
    ∃ u ∈ Ioo x (x+1), (x+1)^b-x^b = b*u^(b-1) := by
  have diff (u : ℝ) (hu : 0 < u) : HasDerivAt (fun t : ℝ => t^b) (b*u^(b-1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have cont : ContinuousOn (fun t : ℝ => t^b) (Icc x (x+1)) := by
    intro u hu
    exact (diff u (hx.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^b)
    (fun t : ℝ => b*t^(b-1)) (by linarith : x < x+1) cont
    (fun t ht => diff t (hx.trans ht.1))
  rw [show x+1-x = 1 by ring,div_one] at h
  exact ⟨u,hu,h.symm⟩

theorem increment_lt_twice {d x b : ℝ} (hx : 0 < x) (hxd : x ≤ d)
    (ratio : d+1 ≤ 2*x) (hb : 0 < b) (hb1 : b < 1) :
    (x+1)^b-x^b < 2*((d+1)^b-d^b) := by
  obtain ⟨u,hu,eu⟩ := increment_mvt (b := b) hx
  obtain ⟨v,hv,ev⟩ := increment_mvt (b := b) (hx.trans_le hxd)
  have hupos := hx.trans hu.1
  have hvpos := hx.trans (lt_of_le_of_lt hxd hv.1)
  have bound : (2*u)^(b-1) ≤ v^(b-1) :=
    Real.rpow_le_rpow_of_nonpos hvpos (by linarith [hu.1,hv.2]) (by linarith)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hupos.le] at bound
  have scale : (1/2 : ℝ) < (2 : ℝ)^(b-1) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show (-1 : ℝ) < b-1 by linarith)
    simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),one_div] using h
  have lt := mul_lt_mul_of_pos_right scale (Real.rpow_pos_of_pos hupos (b-1))
  rw [eu,ev]
  nlinarith only [mul_lt_mul_of_pos_left (lt.trans_le bound) hb]

theorem transfer_gain {d x b p : ℝ} {s : ℕ} (hx : 0 < x) (hxd : x+1 ≤ d)
    (ratio : d+1 ≤ 2*x) (hb : 0 < b) (hb1 : b < 1) (hp : 0 ≤ p) (hs : 1 ≤ s) :
    0 < s*((d+1)^b-(x+1)^b) - (1-p)*(d^b-x^b) + ((d+1)^b-d^b) := by
  have hi := increment_lt_twice hx (by linarith : x ≤ d) ratio hb hb1
  have a : 0 ≤ (d+1)^b-(x+1)^b :=
    sub_nonneg.mpr (Real.rpow_le_rpow (by linarith) (by linarith) hb.le)
  have c : 0 ≤ d^b-x^b := sub_nonneg.mpr (Real.rpow_le_rpow hx.le (by linarith) hb.le)
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  nlinarith only [hi,mul_nonneg (sub_nonneg.mpr hsr) a,mul_nonneg hp c]

noncomputable def degreeLoss (a t : ℝ) : ℝ := t^a-(t+1)^a

theorem degreeLoss_le {a t : ℝ} (ha : a < 0) (ht : 2 ≤ t) :
    degreeLoss a t ≤ 1/4 := by
  have tpos : 0 < t := by linarith
  have t1pos : 0 < t+1 := by linarith
  have point : t+1 ≤ t*t := by nlinarith [mul_nonneg (by linarith : 0 ≤ t-2) (by linarith : 0 ≤ t)]
  have lower := Real.rpow_le_rpow_of_nonpos t1pos point ha.le
  rw [Real.mul_rpow tpos.le tpos.le] at lower
  unfold degreeLoss
  nlinarith only [lower,sq_nonneg (t^a-1/2)]

private theorem two_mul_rpow_lt {b e : ℝ} (hb : 0 < b) (hb1 : b < 1) (he : 1 ≤ e) :
    (1/2) * e^(b-1) < (e+1)^(b-1) := by
  have epos : 0 < e := by linarith
  have h := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < e+1)
    (by linarith : e+1 ≤ 2*e) (show b-1 ≤ 0 by linarith)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) epos.le] at h
  have scale : (1/2 : ℝ) < (2 : ℝ)^(b-1) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show (-1 : ℝ) < b-1 by linarith)
    simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),one_div] using h
  exact (mul_lt_mul_of_pos_right scale (Real.rpow_pos_of_pos epos _)).trans_le h

noncomputable def leafGain (a b t e : ℝ) : ℝ := (e+1)^b-degreeLoss a t * e^b

theorem leafGain_strictMono_eccentricity {a b t : ℝ}
    (ha : a < 0) (hb : 0 < b) (hb1 : b < 1) (ht : 2 ≤ t) :
    StrictMonoOn (leafGain a b t) (Ici 1) := by
  have diff (e : ℝ) (he : 1 ≤ e) :
      HasDerivAt (leafGain a b t)
        (b*(e+1)^(b-1)-degreeLoss a t * (b*e^(b-1))) e := by
    have e0 : e ≠ 0 := by linarith
    have e1 : e+1 ≠ 0 := by linarith
    unfold leafGain
    have h : HasDerivAt (fun x : ℝ => (x+1)^b) (b*(e+1)^(b-1)) e := by
      simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (p := b) (Or.inl e1)).comp e
        ((hasDerivAt_id e).add_const 1)
    exact h.sub ((Real.hasDerivAt_rpow_const (Or.inl e0)).const_mul (degreeLoss a t))
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · exact fun e he => (diff e he).continuousAt.continuousWithinAt
  · intro e he
    have he' : 1 ≤ e := (interior_subset he : e ∈ Ici 1)
    rw [(diff e he').deriv]
    have p := two_mul_rpow_lt hb hb1 he'
    have nonneg : 0 ≤ e^(b-1) := Real.rpow_nonneg (by linarith) _
    have bound := mul_le_mul_of_nonneg_right (degreeLoss_le ha ht) nonneg
    have main : degreeLoss a t * e^(b-1) < (e+1)^(b-1) := by linarith
    nlinarith only [mul_lt_mul_of_pos_left main hb]

theorem degreeLoss_strictAnti {a : ℝ} (ha : a < 0) :
    StrictAntiOn (degreeLoss a) (Ici 2) := by
  have diff (t : ℝ) (ht : 2 ≤ t) :
      HasDerivAt (degreeLoss a) (a*t^(a-1)-a*(t+1)^(a-1)) t := by
    have t0 : t ≠ 0 := by linarith
    have t1 : t+1 ≠ 0 := by linarith
    unfold degreeLoss
    have h : HasDerivAt (fun x : ℝ => (x+1)^a) (a*(t+1)^(a-1)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (p := a) (Or.inl t1)).comp t
        ((hasDerivAt_id t).add_const 1)
    exact (Real.hasDerivAt_rpow_const (Or.inl t0)).sub h
  apply strictAntiOn_of_deriv_neg (convex_Ici 2)
  · exact fun t ht => (diff t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : 2 ≤ t := (interior_subset ht : t ∈ Ici 2)
    rw [(diff t ht').deriv]
    have h := Real.rpow_lt_rpow_of_neg (by linarith : 0 < t) (by linarith : t < t+1)
      (show a-1 < 0 by linarith)
    nlinarith only [mul_lt_mul_of_neg_left h ha]

end SmallPowerInequalities
