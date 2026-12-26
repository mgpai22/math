import MetricPDHG
import InteriorDualLift
import GeneralFarkas
import CertTemplate

/- Tests for the four modules on small rational LPs, and the axioms of every main theorem.
   The kernel checks each example. Concrete data meet the hypotheses of the central results of each
   module, so those are not vacuous. The negative tests show that the checks reject wrong
   certificates. -/
namespace GeneralLP.Test

open Lean.Grind Std

def vec (l : List Rat) (j : Fin 3) : Rat := l.getD j.val 0
def mat (l : List (List Rat)) (i j : Fin 3) : Rat := (l.getD i.val []).getD j.val 0
def boxes (l : List (Box Rat)) (i : Fin 3) : Box Rat := l.getD i.val ⟨none, none⟩

/-! ### An LP with every kind of bound

     min  2 x0 + 3 x1 - x2
     s.t. x0 + x1        >= 4        (no upper side)
          x0 - x1 + 2 x2  = 1
                    x2   <= 3        (no lower side)
          x0 >= 0,  x1 >= 0,  x2 free
   The optimal value is 19/2 at x = (0, 4, 5/2) with prices y = (5/2, -1/2, 0). -/
def lp : LP Rat (Fin 3) (Fin 3) where
  rows := [0, 1, 2]
  cols := [0, 1, 2]
  A := mat [[1, 1, 0], [1, -1, 2], [0, 0, 1]]
  c := vec [2, 3, -1]
  rowBox := boxes [⟨some 4, none⟩, ⟨some 1, some 1⟩, ⟨none, some 3⟩]
  colBox := boxes [⟨some 0, none⟩, ⟨some 0, none⟩, ⟨none, none⟩]

def xopt := vec [0, 4, 5/2]
def yopt := vec [5/2, -1/2, 0]

theorem all3 (j : Fin 3) : j ∈ [0, 1, 2] := by revert j; decide

/-! ### Theorem 2 -/

/-- Weak duality holds with equality here. -/
theorem lp_optimal : lp.Feasible 0 xopt ∧ lp.DualFeasible yopt ∧ lp.dualObj yopt = 19/2 ∧
    lp.cost xopt = 19/2 := by decide +kernel

example (x : Fin 3 → Rat) (h : lp.Feasible 0 x) : 19/2 ≤ lp.cost x := by
  have := lp.weak_duality_exact h lp_optimal.2.1
  rwa [lp_optimal.2.2.1] at this

/-- `yhat` prices columns 0 and 1 at -1/10, so two columns fail. `yint` clears them by 3/2. The free
column has slack 0 in both points, as it must. -/
def yhat := vec [13/5, -1/2, 0]
def yint := vec [1, -1/2, 0]
def err := vec [1/10, 1/10, 0]
def slack := vec [3/2, 3/2, 0]

theorem yhat_fails : lp.unboundedFailures yhat = 2 ∧ ¬lp.DualFeasible yhat := by decide +kernel

theorem lifted :
    let t := tstar lp.sides (Sum.elim (fun _ => 0) err) (Sum.elim (fun _ => 0) slack)
    0 ≤ t ∧ t < 1 ∧ lp.DualFeasible (mix (1 - t) t yhat yint) ∧
      lp.unboundedFailures (mix (1 - t) t yhat yint) = 0 ∧
      lp.dualObj yhat - lp.dualObj (mix (1 - t) t yhat yint) ≤
        t * (lp.dualObj yhat - lp.dualObj yint) :=
  lp.universal_lift (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Direct evaluation agrees: t = 1/16, the lifted value is 19/2, and the loss bound is tight. -/
example :
    tstar lp.sides (Sum.elim (fun _ => 0) err) (Sum.elim (fun _ => 0) slack) = 1/16 ∧
    lp.dualObj (mix (1 - 1/16) (1/16) yhat yint) = 19/2 ∧
    lp.dualObj yhat - 19/2 = 1/16 * (lp.dualObj yhat - lp.dualObj yint) := by decide +kernel

/-- A smaller weight leaves a failure, so `tstar` is the least one here. -/
example : ¬lp.DualFeasible (mix (1 - 1/17) (1/17) yhat yint) := by decide +kernel

/-- The ray (-1, 0, 0) violates the sign of row 0, but the ray lift allows it because `yhat` has row
slack 13/5. The step 1/10 repairs both columns. -/
example : lp.DualFeasible (mix 1 (1/10) yhat (vec [-1, 0, 0])) ∧
    lp.dualObj yhat + 1/10 * (lp.withCost fun _ => 0).dualObj (vec [-1, 0, 0]) ≤
      lp.dualObj (mix 1 (1/10) yhat (vec [-1, 0, 0])) :=
  lp.ray_lift (rerr := vec [-13/5, 0, 0]) (rdelta := vec [-1, 0, 0]) (cerr := err)
    (cdelta := vec [1, 1, 0]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Theorem 1 -/

def ones := vec [1, 1, 1]
/-- Row weights, the induced column weights, and the steps of `induced_weight_stable`. -/
def s := vec [4, 1, 1/2]
def eta : Rat := 9/10
def C := hatCol lp.rows lp.A ones ones
def Rw := hatRow lp.cols lp.A ones ones
def t := induced lp.rows lp.A ones ones s
def tau : Fin 3 → Rat := fun j => stepOf eta (C j * t j)
def sigma : Fin 3 → Rat := fun i => eta * s i / Rw i

example : t 0 = 5/2 ∧ t 1 = 5/2 ∧ t 2 = 5/6 ∧ tau 0 = 9/50 ∧ sigma 0 = 9/5 := by decide +kernel

theorem tau_pos : ∀ j ∈ lp.cols, 0 < tau j := by decide +kernel
theorem sigma_pos : ∀ i ∈ lp.rows, 0 < sigma i := by decide +kernel

theorem lp_stable : Stable lp.rows lp.cols lp.A (fun i j => 1 * (ones i * s i) * (1 / ones j))
    (fun i j => 1 / (1 * (ones i * s i) * (1 / ones j))) (fun j => 1 / tau j) (fun i => 1 / sigma i)
    eta :=
  induced_weight_stable (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tau_pos sigma_pos (by decide +kernel) (by decide +kernel)

example (z : PD Rat (Fin 3) (Fin 3)) (h : z (.inl 1) ≠ 0) :
    0 < formM lp.rows lp.cols lp.A (fun j => 1 / tau j) (fun i => 1 / sigma i) z z :=
  positive_definite lp_stable (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (.inl ⟨1, by decide, h⟩)

/-- The short rule on the matrix scaled by 1/4, where row and column sums are at most 1. -/
def quarter : Fin 3 → Rat := fun _ => 1/4
example : Stable lp.rows lp.cols lp.A (fun i j => 2 * 1 * (quarter i * s i) * (1 / ones j))
    (fun i j => 1 / (2 * 1 * (quarter i * s i) * (1 / ones j)))
    (fun j => 1 / stepOf (eta * 1) (2 * induced lp.rows lp.A quarter ones s j))
    (fun i => 1 / (eta * (2 * (s i * (1/4 * (1/4)))))) eta :=
  induced_weight_stable_normalized (cmax := 1) (rmax := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Steps 4 times too long break positivity, so the step condition is not idle. -/
example : ∃ z, formM lp.rows lp.cols lp.A (fun j => 1 / (4 * tau j)) (fun i => 1 / (4 * sigma i)) z z
    < 0 := by
  refine ⟨fun | .inl _ => 1 | .inr i => vec [4, 3/2, 1] i, by decide +kernel⟩

/-- The bound over the integers, with weights 2 and 1 on both sides of one entry. -/
example (x y : Int) : 2 * absv (pair [()] [()] (fun _ _ => -3) (fun _ => y) fun _ => x) ≤
    (total [()] fun _ => (total [()] fun _ => absv (-3) * 2) * (x * x)) +
      total [()] fun _ => (total [()] fun _ => absv (-3) * 1) * (y * y) :=
  weighted_cauchy_schwarz [()] [()] (fun _ _ => -3) (p := fun _ _ => 2) (q := fun _ _ => 1)
    (by decide) (by decide) _ _

def zopt : PD Rat (Fin 3) (Fin 3) := Sum.elim xopt yopt
def T := lp.pdhg tau sigma

theorem lp_ordered : lp.Ordered := by
  unfold LP.Ordered Box.Ordered; decide +kernel

/-- The optimal pair is a fixed point of the update, and the zero vector is not. -/
example : (∀ j, T zopt (.inl j) = zopt (.inl j)) ∧ (∀ i, T zopt (.inr i) = zopt (.inr i)) ∧
    T (fun _ => 0) (.inr 0) = 36/5 := by decide +kernel

theorem zopt_optimal : lp.OptimalPair zopt :=
  ⟨lp_optimal.1, lp_optimal.2.1, lp_optimal.2.2.1.trans lp_optimal.2.2.2.symm⟩

def iter := halpernSeq T fun _ => 0

/-- The rate for every k, on this LP, from the zero start. -/
theorem lp_rate (k : Nat) :
    let M := formM lp.rows lp.cols (LP.neg lp.A) (fun j => 1 / tau j) (fun i => 1 / sigma i)
    ((k : Rat) + 1) * ((k : Rat) + 1) * M (fun e => iter k e - T (iter k) e)
      (fun e => iter k e - T (iter k) e) ≤ M (fun e => 0 - zopt e) fun e => 0 - zopt e :=
  lp.halpern_pdhg_rate lp_ordered tau_pos sigma_pos lp_stable (by decide +kernel) all3 all3
    (halpernSeq_spec T fun _ => 0) zopt_optimal k

/-- Direct evaluation at k = 0 and k = 1 agrees with the theorem and is not trivially 0. -/
example :
    let M := formM lp.rows lp.cols (LP.neg lp.A) (fun j => 1 / tau j) (fun i => 1 / sigma i)
    let g := fun k e => iter k e - T (iter k) e
    0 < M (g 0) (g 0) ∧ M (g 0) (g 0) ≤ M zopt zopt ∧ 0 < 4 * M (g 1) (g 1) ∧
      4 * M (g 1) (g 1) ≤ M zopt zopt := by decide +kernel

/-! ### Theorem 3 -/

/-- Row 0 says 2 x >= 5 and row 1 says x <= 2, on one free column. -/
def par : LP Rat (Fin 3) (Fin 3) where
  rows := [0, 1]
  cols := [0]
  A := mat [[2], [1]]
  c := vec []
  rowBox := boxes [⟨some 5, none⟩, ⟨none, some 2⟩]
  colBox := boxes []

theorem par_proportional : ∀ j ∈ par.cols, par.A 0 j = 2 * par.A 1 j := by decide +kernel

example (x : Fin 3 → Rat) : ¬par.Feasible 0 x :=
  par.parallel_infeasible (by decide) (by decide) (by decide +kernel) par_proportional rfl rfl
    (by decide +kernel) x

/-- The bound (5 - 2 * 2) / (1 + 2) = 1/3, and a plan that attains it. -/
example (eps : Rat) (x : Fin 3 → Rat) (h : par.Feasible eps x) : (5 - 2 * 2) / (1 + 2) ≤ eps :=
  par.parallel_eps_ge (by decide) (by decide) (by decide +kernel) par_proportional rfl rfl h
example : par.Feasible (1/3) (vec [7/3]) ∧ ¬par.Feasible (33/100) (vec [7/3]) := by decide +kernel

/-- Two equal rows of n unit coefficients with crossed sides: alpha = 1 gives eps >= (l - u) / 2. -/
example (n : Nat) (l u eps : Rat) (x : Nat → Rat)
    (h : (LP.mk [true, false] (List.range n) (fun _ _ => 1) (fun _ => 0)
      (fun i => if i then ⟨some l, none⟩ else ⟨none, some u⟩) fun _ => ⟨some 0, none⟩).Feasible
        eps x) : (l - 1 * u) / (1 + 1) ≤ eps :=
  LP.parallel_eps_ge _ (i1 := true) (i2 := false) (by simp) (by simp) (by decide)
    (by simp) rfl rfl h

/-- x >= 1 and -x >= 0: alpha = -1 gives eps >= 1/2, and x = 1/2 attains it. -/
def anti : LP Rat (Fin 3) (Fin 3) :=
  { par with A := mat [[1], [-1]], rowBox := boxes [⟨some 1, none⟩, ⟨some 0, none⟩] }
example (eps : Rat) (x : Fin 3 → Rat) (h : anti.Feasible eps x) : 1/2 ≤ eps := by
  have := anti.antiparallel_gap (alpha := -1) (i1 := 0) (i2 := 1) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) rfl rfl h
  grind
example : anti.Feasible (1/2) (vec [1/2]) := by decide +kernel

/-- x0 + x1 >= 4 with x0 <= 1 and x1 <= 2: no two rows conflict, and the multiplier 1 proves it. -/
def farkas : LP Rat (Fin 3) (Fin 3) where
  rows := [0]
  cols := [0, 1]
  A := mat [[1, 1]]
  c := vec []
  rowBox := boxes [⟨some 4, none⟩]
  colBox := boxes [⟨none, some 1⟩, ⟨some 0, some 2⟩]

example (x : Fin 3 → Rat) : ¬farkas.Feasible 0 x :=
  farkas.farkas_certificate (y := fun _ => 1) (by decide +kernel) (by decide +kernel) x

example (eps : Rat) (x : Fin 3 → Rat) (h : farkas.Feasible eps x) : 1 ≤ eps := by
  have := (farkas.farkas_certificate_eps_ge (y := fun _ => 1) (by decide +kernel) (by decide +kernel)
    h).2
  have e : (farkas.rowLower (fun _ => 1) - farkas.colUpper fun _ => 1) / farkas.norm1 (fun _ => 1) =
    1 := by decide +kernel
  rwa [e] at this
example : farkas.Feasible 1 (vec [1, 2]) := by decide +kernel

/-- Negative tests: a multiplier of the wrong sign fails the sign test. A feasible LP has no
certificate. -/
example : ¬farkas.FarkasSigns fun _ => -1 := by decide +kernel
example (y : Fin 3 → Rat) (h : lp.FarkasSigns y) : ¬lp.colUpper y < lp.rowLower y :=
  fun gap => lp.farkas_certificate h gap xopt lp_optimal.1

/-! ### Theorem 4 -/

/-- Exact optimality: gap 0 from one evaluated test. -/
theorem lp_gap_zero : lp.checkCert xopt yopt 0 0 1 = true := by decide +kernel
example (x : Fin 3 → Rat) (h : lp.Feasible 0 x) : (lp.cost xopt - lp.cost x) / lp.cost x ≤ 0 / 1 :=
  ((LP.checkCert_sound lp_gap_zero).2 x h).2

example (x : Fin 3 → Rat) (h : lp.Feasible 0 x) : lp.cost xopt ≤ lp.cost x :=
  (exact_optimal (D := 19/2) (P := 19/2) (scale := 1) (by decide +kernel) lp_optimal.1
    (by decide +kernel) (fun x h => by
      have := lp.weak_duality_exact h lp_optimal.2.1
      rwa [lp_optimal.2.2.1] at this) (by decide +kernel)).2.2 x h

/-- A gap in ppm at eps = 10^-9 with a perturbed plan and perturbed prices. The same test rejects 1
ppm, a price vector with failing columns, and an infeasible plan. -/
def xnear := vec [0, 4, 24999/10000]
def ynear := vec [24999/10000, -1/2, 0]
example : lp.checkCert xnear ynear (1/1000) 1000 (10^6) = true := by decide +kernel
example : lp.checkCert xnear ynear (1/1000) 1 (10^6) = false := by decide +kernel
example : lp.checkCert xnear yhat (1/1000) 1000 (10^6) = false := by decide +kernel
example : lp.checkCert (vec [0, 3, 2]) ynear (1/1000) 1000 (10^6) = false := by decide +kernel

/-- A negative optimal value: min -x0 with 0 <= x0 <= 2. The normaliser 1 + |P| + |D| = 5 gives gap
0, where the ratio (P - D) / D has a negative denominator. -/
def neg : LP Rat (Fin 3) (Fin 3) :=
  { par with rows := [], c := vec [-1], colBox := boxes [⟨some 0, some 2⟩] }
example (x : Fin 3 → Rat) (h : neg.Feasible 0 x) :
    (neg.cost (vec [2]) - neg.cost x) / 5 ≤ 0 / 1 :=
  neg.certified_gap (y := vec []) (D0 := -2) (Y1 := 0) (P := -2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) x h

/-- The integer template: P = 1000001 / 7 and D = 1000000 / 7 give 1 ppm. -/
example : ((1000001 : Int) / (7 : Int) - (1000000 : Int) / (7 : Int) : Rat) /
    ((1000000 : Int) / (7 : Int)) ≤ (1 : Int) / (1000000 : Int) :=
  gap_template_int (by decide) (by decide) (by decide) (by decide)

end GeneralLP.Test

/-! ### Axioms -/
open GeneralLP

-- Theorem 1
#print axioms weighted_cauchy_schwarz
#print axioms multi_weight_bound
#print axioms formM_eq_apply
#print axioms coercive
#print axioms operator_norm
#print axioms positive_definite
#print axioms metric_change
#print axioms multi_weight_stable
#print axioms multi_weight_coercive
#print axioms block_weight_coercive
#print axioms induced_weight_stable
#print axioms induced_weight_stable_normalized
#print axioms induced_weight_norm
#print axioms every_positive_weight
#print axioms Metric.relaxation_identity
#print axioms Metric.reflection_identity
#print axioms Metric.halpern_identity
#print axioms Metric.relaxed_contraction
#print axioms Metric.firm_contraction
#print axioms Metric.fejer
#print axioms Metric.reflected_nonexpansive
#print axioms Metric.halpern_bounded
#print axioms Metric.halpern_potential
#print axioms Metric.halpern_rate
#print axioms Metric.restart_contraction
#print axioms halpernSeq_spec
#print axioms step_firm
#print axioms metricM
#print axioms LP.pdhg_firm
#print axioms LP.optimal_of_fixed
#print axioms LP.fixed_of_optimal
#print axioms LP.halpern_pdhg_rate
#print axioms LP.halpern_pdhg_rate_diagonal
#print axioms norm_step_fails
-- Theorem 2
#print axioms Box.val_le
#print axioms Box.val_blend
#print axioms Box.val_eq_sign
#print axioms LP.weak_duality_widened
#print axioms LP.weak_duality
#print axioms LP.weak_duality_exact
#print axioms LP.dualFeasible_iff_no_failures
#print axioms LP.general_lift
#print axioms LP.interior_lift
#print axioms LP.interior_lift_bound
#print axioms LP.dualFeasible_convex
#print axioms LP.ray_lift
#print axioms tstar_spec
#print axioms LP.universal_lift
#print axioms drop_convention_fails
-- Theorem 3
#print axioms LP.parallel_gap
#print axioms LP.antiparallel_gap
#print axioms LP.antiparallel_gap_upper
#print axioms LP.parallel_infeasible
#print axioms LP.parallel_eps_ge
#print axioms parallel_eps_sharp
#print axioms LP.farkas_gap
#print axioms LP.farkas_infeasible
#print axioms LP.farkas_certificate
#print axioms LP.farkas_gap_all
#print axioms LP.farkas_norm_pos
#print axioms LP.farkas_eps_ge
#print axioms LP.farkas_certificate_eps_ge
-- Theorem 4
#print axioms rel_gap_iff
#print axioms gap_template
#print axioms rel_gap_transfer
#print axioms certified_interval
#print axioms exact_optimal
#print axioms LP.certified_interval
#print axioms LP.certified_gap
#print axioms gap_template_int
#print axioms LP.checkCert_sound
-- Test instances
#print axioms GeneralLP.Test.lifted
#print axioms GeneralLP.Test.lp_stable
#print axioms GeneralLP.Test.lp_rate
#print axioms GeneralLP.Test.lp_gap_zero
