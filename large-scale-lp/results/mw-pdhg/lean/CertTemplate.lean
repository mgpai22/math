import InteriorDualLift

/- Theorem 4. A reusable template that turns verified numbers into a certified optimality interval.

   An exact external checker supplies
     D0  <= dual objective,  Y1 >= ||y||_1,  eps >= 0,  P >= cost of an eps-feasible plan.
   The template needs one more inequality, (P - D_eps) * scale <= k * D_eps with
   D_eps = D0 - eps * Y1 > 0, and returns (P - D_eps) / D_eps <= k / scale and the interval
   D_eps <= OPT_eps <= P. The choice scale = 10^6 states k in ppm. The choice k = 0 states gap 0.
   For an LP whose optimal value is not positive, use `rel_gap_of_check` with any positive N, for
   example N = 1 + |P| + |D|, or the absolute gap. -/
namespace GeneralLP

open Lean.Grind Std

universe u v w
variable {R : Type u} {I : Type v} {J : Type w}

section Field
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The general step for any positive normaliser `N`. The converse also holds, so the test is
exact. -/
theorem rel_gap_iff {P D N k scale : R} (hN : 0 < N) (hs : 0 < scale) :
    (P - D) / N ≤ k / scale ↔ (P - D) * scale ≤ k * N := by
  rw [div_le_iff hN]
  have e : k / scale * N = (k * N) / scale := by grind
  rw [e, le_div_iff hs]

/-- **Theorem 4, arithmetic core.** -/
theorem gap_template {D0 Y1 eps P k scale : R} (hs : 0 < scale) (pos : 0 < D0 - eps * Y1)
    (check : (P - (D0 - eps * Y1)) * scale ≤ k * (D0 - eps * Y1)) :
    (P - (D0 - eps * Y1)) / (D0 - eps * Y1) ≤ k / scale :=
  (rel_gap_iff pos hs).mpr check

/-- A gap against the lower bound also holds against each true value `V >= D > 0`. -/
theorem rel_gap_transfer {P D V k scale : R} (hs : 0 < scale) (hk : 0 ≤ k) (pos : 0 < D)
    (lower : D ≤ V) (check : (P - D) * scale ≤ k * D) : (P - V) / V ≤ k / scale := by
  rw [rel_gap_iff (by grind) hs]
  have a := OrderedRing.mul_le_mul_of_nonneg_left lower hk
  have b := OrderedRing.mul_le_mul_of_nonneg_right lower (show 0 ≤ scale by grind)
  grind

/-- **Certified interval, abstract form.** `Feasible` and `cost` are arbitrary, so an objective
constant or an external checker fits without change. -/
theorem certified_interval {X : Type v} {Feasible : X → Prop} {cost : X → R} {best : X}
    {D P k scale : R} (hs : 0 < scale) (hk : 0 ≤ k) (pos : 0 < D)
    (plan : Feasible best) (upper : cost best ≤ P) (lower : ∀ x, Feasible x → D ≤ cost x)
    (check : (P - D) * scale ≤ k * D) :
    D ≤ cost best ∧ cost best ≤ P ∧ (P - D) / D ≤ k / scale ∧
      ∀ x, Feasible x → (cost best - cost x) / cost x ≤ k / scale := by
  refine ⟨lower best plan, upper, (rel_gap_iff pos hs).mpr check, fun x hx => ?_⟩
  have hx' := lower x hx
  have ht := (rel_gap_iff (show 0 < cost x by grind) hs).mp
    (rel_gap_transfer hs hk pos hx' check)
  rw [rel_gap_iff (by grind) hs]
  have := OrderedRing.mul_le_mul_of_nonneg_right upper (show 0 ≤ scale by grind)
  grind

/-- **Exact 0-gap.** When the check passes with `k = 0`, the plan is optimal and `P` is the optimal
value. -/
theorem exact_optimal {X : Type v} {Feasible : X → Prop} {cost : X → R} {best : X} {D P scale : R}
    (hs : 0 < scale) (plan : Feasible best) (upper : cost best ≤ P)
    (lower : ∀ x, Feasible x → D ≤ cost x) (check : (P - D) * scale ≤ 0) :
    cost best = P ∧ P = D ∧ ∀ x, Feasible x → cost best ≤ cost x := by
  have h := (le_div_iff (a := P - D) (b := 0) hs).mpr check
  have z : (0 : R) / scale = 0 := by grind
  have := lower best plan
  exact ⟨by grind, by grind, fun x hx => by have := lower x hx; grind⟩

variable [DecidableLE R]

/-- **Theorem 4 for a general LP.** Everything on the left of the last colon is what an exact checker
verifies. `D0` may be rounded down, and `Y1` and `P` may be rounded up. -/
theorem LP.certified_interval (lp : LP R I J) {xbest : J → R} {y : I → R}
    {D0 Y1 eps P k scale : R} (heps : 0 ≤ eps) (hs : 0 < scale) (hk : 0 ≤ k)
    (plan : lp.Feasible eps xbest) (upper : lp.cost xbest ≤ P)
    (dual : lp.DualFeasible y) (hD : D0 ≤ lp.dualObj y) (hY : lp.norm1 y ≤ Y1)
    (pos : 0 < D0 - eps * Y1)
    (check : (P - (D0 - eps * Y1)) * scale ≤ k * (D0 - eps * Y1)) :
    D0 - eps * Y1 ≤ lp.cost xbest ∧ lp.cost xbest ≤ P ∧
      (P - (D0 - eps * Y1)) / (D0 - eps * Y1) ≤ k / scale ∧
      ∀ x, lp.Feasible eps x → D0 - eps * Y1 ≤ lp.cost x ∧
        (lp.cost xbest - lp.cost x) / lp.cost x ≤ k / scale := by
  have lower : ∀ x, lp.Feasible eps x → D0 - eps * Y1 ≤ lp.cost x := fun x hx => by
    have a := lp.weak_duality hx dual
    have b := OrderedRing.mul_le_mul_of_nonneg_left hY heps
    unfold LP.dualBound at a
    grind
  obtain ⟨a, b, c, d⟩ := GeneralLP.certified_interval hs hk pos plan upper lower check
  exact ⟨a, b, c, fun x hx => ⟨lower x hx, d x hx⟩⟩

/-- The sign-free version: any positive normaliser `N`, any sign of the optimal value. -/
theorem LP.certified_gap (lp : LP R I J) {xbest : J → R} {y : I → R}
    {D0 Y1 eps P N k scale : R} (heps : 0 ≤ eps) (hs : 0 < scale) (hN : 0 < N)
    (upper : lp.cost xbest ≤ P)
    (dual : lp.DualFeasible y) (hD : D0 ≤ lp.dualObj y) (hY : lp.norm1 y ≤ Y1)
    (check : (P - (D0 - eps * Y1)) * scale ≤ k * N) (x : J → R) (hx : lp.Feasible eps x) :
    (lp.cost xbest - lp.cost x) / N ≤ k / scale := by
  have a := lp.weak_duality hx dual
  have b := OrderedRing.mul_le_mul_of_nonneg_left hY heps
  rw [rel_gap_iff hN hs]
  have c : lp.cost xbest - lp.cost x ≤ P - (D0 - eps * Y1) := by
    unfold LP.dualBound at a
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_right c (show 0 ≤ scale by grind)
  grind

end Field

/-! ### Integer checks for rational data -/

/-- **Theorem 4, integer form.** The bounds are `Pn / den` and `Dn / den` over one common
denominator, and `k` and `scale` are integers. One integer comparison certifies the rational gap. -/
theorem gap_template_int {Pn Dn den k scale : Int} (hden : 0 < den) (hs : 0 < scale) (pos : 0 < Dn)
    (check : (Pn - Dn) * scale ≤ k * Dn) :
    ((Pn : Rat) / den - (Dn : Rat) / den) / ((Dn : Rat) / den) ≤ (k : Rat) / scale := by
  have hd : (0 : Rat) < den := by exact_mod_cast hden
  have hD : (0 : Rat) < Dn := by exact_mod_cast pos
  have hS : (0 : Rat) < scale := by exact_mod_cast hs
  have c : ((Pn : Rat) - Dn) * scale ≤ k * Dn := by exact_mod_cast check
  have e : ((Pn : Rat) / den - (Dn : Rat) / den) / ((Dn : Rat) / den) = ((Pn : Rat) - Dn) / Dn := by
    grind
  rw [e]
  exact (rel_gap_iff hD hS).mpr c

/-- A single decidable test for a small rational LP. `decide +kernel` can evaluate it. -/
def LP.checkCert (lp : LP Rat I J) (x : J → Rat) (y : I → Rat)
    (eps k scale : Rat) : Bool :=
  decide (0 ≤ eps ∧ 0 < scale ∧ 0 ≤ k ∧ lp.Feasible eps x ∧ lp.DualFeasible y ∧
    0 < lp.dualBound eps y ∧
    (lp.cost x - lp.dualBound eps y) * scale ≤ k * lp.dualBound eps y)

theorem LP.checkCert_sound {lp : LP Rat I J} {x : J → Rat}
    {y : I → Rat} {eps k scale : Rat} (h : lp.checkCert x y eps k scale = true) :
    lp.Feasible eps x ∧ ∀ x', lp.Feasible eps x' →
      lp.dualBound eps y ≤ lp.cost x' ∧ (lp.cost x - lp.cost x') / lp.cost x' ≤ k / scale := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := _root_.of_decide_eq_true h
  have := lp.certified_interval h1 h2 h3 h4 Rat.le_refl h5 Rat.le_refl Rat.le_refl h6 h7
  exact ⟨h4, this.2.2.2⟩

end GeneralLP
