import TestAll

/- Tests for the adaptive part of MetricPDHG.lean on the rational LP of TestAll.lean, and the axioms of
   every adaptive theorem. A concrete run with a weight change meets every hypothesis of the two final
   theorems, so they are not vacuous. -/
namespace GeneralLP.Test.Adaptive

open Lean.Grind Std

/-! ### The distortion factor -/

/-- For `eta = 1/2` a step ratio of 9/8 costs the factor 5/4. Two uses of coercivity give 27/8, and
for equal weights they still give 3, where the direct factor is 1. -/
example : distortion (1/2 : Rat) (9/8) = 5/4 ∧ (9/8 : Rat) * ((1 + 1/2) / (1 - 1/2)) = 27/8 ∧
    distortion (1/2 : Rat) 1 = 1 ∧ (1 : Rat) * ((1 + 1/2) / (1 - 1/2)) = 3 := by decide +kernel

/-- Weights that change by the factors 1/2 and 2 change the exact steps by factors in [1/4, 4]. -/
def wx' := vec [1/2, 2, 1]
def wy' := vec [2, 1, 1/2]
example :
    let tau := tauOf lp.rows lp.A (1/2) ones ones
    let tau' := tauOf lp.rows lp.A (1/2) wx' wy'
    let M := fun z => formM lp.rows lp.cols lp.A (fun j => 1 / tau j)
      (fun i => 1 / sigmaOf lp.cols lp.A (1/2) ones ones i) z z
    let M' := fun z => formM lp.rows lp.cols lp.A (fun j => 1 / tau' j)
      (fun i => 1 / sigmaOf lp.cols lp.A (1/2) wx' wy' i) z z
    (∀ j ∈ lp.cols, 1 / (2 * 2) ≤ tau' j / tau j ∧ tau' j / tau j ≤ 2 * 2) ∧
      ∀ z, M' z ≤ (2 * 2 - 1/2) / (1 - 1/2) * M z := by
  have h := metric_distortion_of_weight_ratio (rows := lp.rows) (cols := lp.cols) lp.A (wx := ones)
    (wx' := wx') (wy := ones) (wy' := wy') (eta := 1/2) (r := 2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨h.1, h.2.2.1⟩

/-- The schedule `1 / (t+1)^2`: every product of `1 + 1 / (t+1)^2` is at most 27. -/
example (t : Nat) :
    prodTo (fun s => 1 + 1 * (1 / (((s : Rat) + 1) * ((s : Rat) + 1)))) t ≤ (3 / (3 - 2 * 1)) ^ 3 :=
  prodTo_inv_sq_le (R := Rat) (c := 1) (n := 3) (by decide +kernel) (by decide +kernel) t

/-! ### A run whose weights change after the first epoch -/

def wx (t : Nat) (_ : Fin 3) : Rat := if t = 0 then 1 else 2
def wy (t : Nat) (_ : Fin 3) : Rat := if t = 0 then 1 else 2
def r (t : Nat) : Rat := if t = 0 then 2 else 1

theorem run : lp.WeightRun wx wy r r where
  x_pos t _ _ := by unfold wx; split <;> decide +kernel
  y_pos t _ _ := by unfold wy; split <;> decide +kernel
  one_le_x t := by unfold r; split <;> decide +kernel
  one_le_y t := by unfold r; split <;> decide +kernel
  change t := by
    cases t with
    | zero => constructor <;> decide +kernel
    | succ t =>
      constructor <;> intro _ _ <;>
        simp only [wx, wy, r, Nat.succ_ne_zero, ite_false] <;> decide +kernel

theorem variation (t : Nat) : prodTo (fun s => r s * r s) t ≤ 4 := by
  have h : ∀ t, prodTo (fun s => r s * r s) (t + 1) = 4 := fun t => by
    induction t with
    | zero => decide +kernel
    | succ t ih =>
      show prodTo (fun s => r s * r s) (t + 1) * (r (t + 1) * r (t + 1)) = 4
      rw [ih]
      simp only [r, Nat.succ_ne_zero, ite_false]; decide +kernel
  cases t with
  | zero => decide +kernel
  | succ t => rw [h]; decide +kernel

theorem half_pos : (0 : Rat) < 1/2 := by decide +kernel
theorem half_lt : (1/2 : Rat) < 1 := by decide +kernel

theorem rat_arch (a : Rat) : ∃ n : Nat, a ≤ (n : Rat) :=
  ⟨a.ceil.toNat, Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.2 (Int.self_le_toNat _))⟩

/-- The algorithm: `n t` steps with the exact steps of the weights of epoch `t`, then a restart. -/
def iterate (n : Nat → Nat) : Nat → PD Rat (Fin 3) (Fin 3) :=
  Metric.restartSeq (fun t => lp.weightStep (1/2) (wx t) (wy t)) n fun _ => 0

/-- **A complete instance.** On this LP, from the zero start, with weights that change, some epoch length
`K` is enough: whenever each epoch has at least `K` steps, the squared distance to the optimal pairs in
one fixed norm falls by the factor 1/4 per epoch, up to a constant. No hypothesis is left. -/
theorem lp_adaptive : ∃ K : Nat, ∀ n : Nat → Nat, (∀ t, K ≤ n t) → ∀ m : Nat,
    ∃ w, lp.OptimalPair w ∧ (run.metric half_pos half_lt 0).dist (iterate n m) w ≤
      (1/4) ^ m * (4 ^ 2 * (4 ^ 2 * (run.metric half_pos half_lt 0).dist (fun _ => 0) zopt)) := by
  obtain ⟨kappa, _, h⟩ := LP.adaptive_halpern_pdhg_global lp_ordered all3 all3 half_pos half_lt
    (N := 2) (by decide +kernel) zopt_optimal (wx 0) (wy 0) (P := 4)
    (Rsq := (run.metric half_pos half_lt 0).dist (fun _ => 0) zopt) (by decide +kernel)
    (Metric.sq_nonneg _ _)
  obtain ⟨K, hK⟩ := exists_epoch_length rat_arch (kappa := kappa) (rho := 1/4) (by decide +kernel)
  refine ⟨K, fun n hn m => ?_⟩
  obtain ⟨w, ho, _, hw⟩ := h run rfl rfl variation (Metric.restartSeq_spec _ n fun _ => 0)
    Rat.le_refl (rho := 1/4) (by decide +kernel) 0 (fun t _ => hK _ (hn t)) m
  rw [Nat.zero_add] at hw
  exact ⟨w, ho, hw⟩

/-- The same LP with the residual restart rule. Each epoch may end when the squared residual has fallen by
the factor 16/25, which is the test `r <= 0.8 r_first`, and that test passes in every epoch after at most
`K` steps. The residual then falls by 16/25 per epoch up to a constant. -/
theorem lp_restart_rule : ∃ K : Nat, ∀ n : Nat → Nat,
    let res := fun t v => (run.metric half_pos half_lt t).dist v (lp.weightStep (1/2) (wx t) (wy t) v)
    let inner := fun t => halpernSeq (lp.weightStep (1/2) (wx t) (wy t)) (iterate n t)
    (∀ t k, K ≤ k → res t (inner t k) ≤ 16/25 * res t (iterate n t)) ∧
      ((∀ t, res t (inner t (n t)) ≤ 16/25 * res t (iterate n t)) → ∀ m : Nat,
        res m (iterate n m) ≤ (16/25) ^ m * (4 ^ 2 * 4 ^ 2 * 4 ^ 2 *
          (4 ^ 2 * (run.metric half_pos half_lt 0).dist (fun _ => 0) zopt))) := by
  obtain ⟨kappa, _, h⟩ := LP.adaptive_halpern_pdhg_restart_rules lp_ordered all3 all3 half_pos half_lt
    (N := 2) (by decide +kernel) zopt_optimal (wx 0) (wy 0) (P := 4)
    (Rsq := (run.metric half_pos half_lt 0).dist (fun _ => 0) zopt) (by decide +kernel)
    (Metric.sq_nonneg _ _)
  obtain ⟨K, hK⟩ := exists_epoch_length rat_arch (kappa := kappa) (rho := 16/25) (by decide +kernel)
  refine ⟨K, fun n => ?_⟩
  intro res inner
  obtain ⟨a, b⟩ := h run rfl rfl variation (Metric.restartSeq_spec _ n fun _ => 0)
    Rat.le_refl (rho := 16/25) (by decide +kernel)
  refine ⟨fun t k hk => b t k (hK k hk), fun rule m => ?_⟩
  have := (a 0 (fun t _ => .inl (rule t)) m).1
  rw [Nat.zero_add] at this
  exact this

/-- The first distance is not 0, so the bound is not trivial. -/
example : 0 < (run.metric half_pos half_lt 0).dist (fun _ => 0) zopt := by decide +kernel

end GeneralLP.Test.Adaptive

/-! ### Axioms -/
open GeneralLP

#print axioms prodTo_mul
#print axioms prodTo_const
#print axioms prodTo_split
#print axioms prodTo_pow
#print axioms sumTo_mul
#print axioms prodTo_nonneg
#print axioms prodTo_le
#print axioms one_le_prodTo
#print axioms le_prodTo
#print axioms prodTo_two_sided
#print axioms pow_le_pow
#print axioms bernoulli
#print axioms prodTo_distortion_le
#print axioms prodTo_mul_one_sub
#print axioms prodTo_one_add_le
#print axioms sumTo_inv_sq
#print axioms prodTo_inv_sq_le
#print axioms root_step
#print axioms sumTo_inv_pow_three_halves
#print axioms ExpLaw.zero
#print axioms ExpLaw.nonneg
#print axioms ExpLaw.mono
#print axioms ExpLaw.prodTo
#print axioms capped_schedule
#print axioms metric_change_direct
#print axioms metric_change_direct_sharp
#print axioms weight_stable
#print axioms of_ratio
#print axioms to_ratio
#print axioms inv_le_of_le_mul
#print axioms stepOf_ratio
#print axioms colLoad_ratio
#print axioms rowLoad_ratio
#print axioms WeightRatio.symm
#print axioms step_ratio_of_weight_ratio
#print axioms distortion_eq
#print axioms one_le_distortion
#print axioms distortion_le_coercive
#print axioms weight_distortion
#print axioms metric_distortion_of_weight_ratio
#print axioms Metric.adaptive_restart_step
#print axioms Metric.adaptive_product
#print axioms Metric.adaptive_global_linear_rate
#print axioms Metric.adaptive_bounded
#print axioms Metric.adaptive_warmup_linear_rate
#print axioms Metric.adaptive_local_linear_rate
#print axioms prodTo_distortion_le_pow
#print axioms LP.one_div_nonneg
#print axioms LP.weightMetric_dist
#print axioms LP.weightMetric_distort
#print axioms LP.fixed_iff_optimal
#print axioms LP.fixed_set_invariant
#print axioms LP.WeightRun.one_le
#print axioms LP.WeightRun.adaptive
#print axioms LP.adaptive_lp_global_convergence
#print axioms LP.adaptive_lp_warmup_convergence
#print axioms LP.adaptive_halpern_pdhg_convergence
#print axioms uniform_bound
#print axioms exists_max
#print axioms put_self
#print axioms put_put
#print axioms put_ne
#print axioms Lin.split
#print axioms Lin.drop
#print axioms Lin.comb
#print axioms Lin.lipschitz
#print axioms window_cross
#print axioms window_low
#print axioms window_high
#print axioms hoffman
#print axioms Near.symm
#print axioms Near.mono
#print axioms Near.mul
#print axioms Box.within_iff
#print axioms Box.Normal.lo_within
#print axioms Box.Normal.hi_within
#print axioms Box.Normal.at_lo
#print axioms Box.Normal.at_hi
#print axioms Box.Normal.close_self
#print axioms Box.Close.cross
#print axioms Box.Close.mono
#print axioms Box.ineqs_iff
#print axioms Box.ineqs_lin
#print axioms Box.close_of_cross
#print axioms total_cross
#print axioms LP.lin_activity
#print axioms LP.lin_combine
#print axioms LP.pdhg_normal_row
#print axioms LP.pdhg_normal_col
#print axioms LP.optimal_normal
#print axioms LP.cross_zero
#print axioms LP.optimal_of_cross
#print axioms LP.error_bound
#print axioms near_of_sq
#print axioms exists_attained
#print axioms LP.pdhg_sharp
#print axioms Metric.cauchy_schwarz
#print axioms Metric.sq_add_le
#print axioms LP.resolvent_change
#print axioms LP.residual_change
#print axioms Metric.residual_image
#print axioms Metric.residual_test_passes
#print axioms Metric.residual_linear_rate
#print axioms Metric.restartSeq_spec
#print axioms LP.WeightRun.step_range
#print axioms LP.WeightRun.metric_range
#print axioms LP.weight_run_sharp
#print axioms exists_epoch_length
#print axioms LP.WeightRun.capped
#print axioms LP.adaptive_halpern_pdhg_global
#print axioms LP.WeightRun.residual
#print axioms LP.adaptive_halpern_pdhg_restart_rules
-- Test instance
#print axioms GeneralLP.Test.Adaptive.lp_adaptive
#print axioms GeneralLP.Test.Adaptive.lp_restart_rule
