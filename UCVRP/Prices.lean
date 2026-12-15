import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
noncomputable section
namespace UC
open Finset
noncomputable def price (u x : ℝ) := min 1 ((x + max (x-u) 0)/(1-u))
noncomputable def bonus (u x : ℝ) := min x (min u (1-x))/(1-u)
noncomputable def b : ℝ := (Real.sqrt 1353 - 33)/12
noncomputable def s : ℝ := 1-2*b
noncomputable def a : ℝ := 1-b/s
noncomputable def g : ℝ := 1-b
noncomputable def rho : ℝ := (51-Real.sqrt 1353)/6
lemma root : 6*b^2+33*b = 11 := by
  unfold b
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1353)]
lemma bb : 0.315 < b ∧ b < 0.316 := by
  have l : 0 ≤ b := by
    unfold b
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1353)
    have := Real.sqrt_nonneg (1353:ℝ)
    nlinarith
  constructor
  · by_contra! e
    nlinarith [root]
  · by_contra! e
    nlinarith [root]
lemma ss : 0.368 < s ∧ s < 0.370 := by unfold s; constructor <;> linarith [bb.1, bb.2]
lemma sp : 0 < s := by linarith [ss.1]
lemma bp : 0 < b := by linarith [bb.1]
lemma gp : 0 < g := by unfold g; linarith [bb.2]
lemma sa : s*a = s-b := by
  unfold a
  field_simp [sp.ne']
lemma aa : 0.14 < a ∧ a < 0.15 := by
  constructor <;> nlinarith [sa,bb.1,bb.2,ss.1,ss.2]
lemma ap : 0 < a := by linarith [aa.1]
lemma ab : a < b := by linarith [aa.2,bb.1]
lemma bh : b < 1/2 := by linarith [bb.2]
lemma sb : b < s := by linarith [bb.2,ss.1]
lemma two : 2+s = rho := by unfold rho s b; ring
lemma crit : b^2-2*s*a = -(s-b)/6 := by
  rw [mul_assoc 2 s a,sa]; unfold s; linarith [root]
lemma crit2 : b*(b-a) ≤ s*a := by
  nlinarith [crit,sa, sb,show a < 1/6 by linarith [aa.2],
    mul_nonneg (sub_nonneg.mpr sb.le) (show 0 ≤ 1/6-a by linarith [aa.2])]
lemma ppos {u x : ℝ} (h : u ≤ 1/2) (hx : 0 ≤ x) : 0 ≤ price u x := by
  exact le_min zero_le_one (div_nonneg (add_nonneg hx (le_max_right ..)) (by linarith))
lemma psat {u x : ℝ} (hu : u ≤ 1/2) (hx : 1/2 ≤ x) : price u x = 1 := by
  unfold price
  rw [max_eq_left (by linarith : 0 ≤ x-u)]
  exact min_eq_left ((le_div_iff₀ (by linarith : 0 < 1-u)).2 (by linarith))
lemma pform {u x : ℝ} (hu : u ≤ 1/2) (hx : x ≤ 1/2) :
    (1-u)*price u x = x+max (x-u) 0 := by
  have hp : 0 < 1-u := by linarith
  have h : (x+max (x-u) 0)/(1-u) ≤ 1 := by
    apply (div_le_iff₀ hp).2
    rcases le_total (x-u) 0 with e | e
    · rw [max_eq_right e]; linarith
    · rw [max_eq_left e]; linarith
  unfold price
  rw [min_eq_right h, mul_div_cancel₀ _ hp.ne']
noncomputable def N (x : ℝ) := b * price a x
noncomputable def P (x : ℝ) := N x + g * price b x
noncomputable def E (x r : ℝ) := P x*r - (1+s)*x
lemma nf {x : ℝ} (h : x ≤ 1/2) : N x = s*(x+max (x-a) 0) := by
  unfold N
  rw [← pform (ab.le.trans bh.le) h,← mul_assoc]
  congr 1
  linarith [sa]
lemma pf {x : ℝ} (h : x ≤ 1/2) : P x = N x + (x+max (x-b) 0) := by
  unfold P g
  rw [pform bh.le h]
lemma gbs : 2*g=1+s := by unfold s g; ring
end UC
