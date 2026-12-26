import LPCore

/- Theorem 2. Universal interior-ray exact dual lifting, for an arbitrary finite LP.

   1. `weak_duality`: D_0(y) - eps * ||y||_1 <= c^T x for each eps-feasible x and dual feasible y.
   2. `interior_lift`: blend an almost feasible price vector with a strictly interior one. The blend
      is exactly dual feasible and loses at most t * (D(y_hat) - D(y_int)).
   3. `ray_lift`: the same with a homogeneous interior ray in place of an interior point.
   4. `tstar`: the least admissible t, in closed form. `universal_lift` is 2 at that weight.

   For y_hat that is not dual feasible, D(y_hat) here means `LP.dualObj`, the endpoint value of
   `Box.val`. The true dual value is minus infinity. A tool that instead counts 0 for a failing column
   uses a different number, and the loss bound is false for it when that column has a nonzero finite
   side. See `drop_convention_fails`. -/
namespace GeneralLP

open Lean.Grind Std

universe u v w
variable {R : Type u} {I : Type v} {J : Type w}

section Ring
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  [DecidableLE R]

namespace LP
variable (lp : LP R I J)

/-! ### Weak duality with widened rows -/

/-- Each row `i` moves outward by `e i` and each column bound by `f j`. -/
theorem weak_duality_widened {e : I → R} {f : J → R} {x : J → R} {y : I → R}
    (primal : lp.Meets e f x) (dual : lp.DualFeasible y) :
    lp.dualObj y - (total lp.rows fun i => e i * absv (y i)) -
      (total lp.cols fun j => f j * absv (lp.reduced y j)) ≤ lp.cost x := by
  have hr := total_le (s := lp.rows)
    (f := fun i => 1 * (lp.rowBox i).val (y i) + (-1) * (e i * absv (y i)))
    (g := fun i => y i * lp.activity x i) fun i hi => by
      have := Box.val_le (dual.1 i hi) (primal.1 i hi); grind
  have hc := total_le (s := lp.cols)
    (f := fun j => 1 * (lp.colBox j).val (lp.reduced y j) + (-1) * (f j * absv (lp.reduced y j)))
    (g := fun j => lp.reduced y j * x j) fun j hj => by
      have := Box.val_le (dual.2 j hj) (primal.2 j hj); grind
  rw [total_lin] at hr hc
  have := lp.lagrangian x y
  unfold dualObj
  grind

/-- Weak duality with the uniform row relaxation `eps`. -/
theorem weak_duality {eps : R} {x : J → R} {y : I → R}
    (primal : lp.Feasible eps x) (dual : lp.DualFeasible y) : lp.dualBound eps y ≤ lp.cost x := by
  have h := lp.weak_duality_widened primal dual
  have z : (total lp.cols fun j => 0 * absv (lp.reduced y j)) = 0 := by
    rw [total_mul]; grind
  rw [z, total_mul] at h
  unfold dualBound norm1
  grind

/-- No loss at `eps = 0`: the dual objective itself is a lower bound. -/
theorem weak_duality_exact {x : J → R} {y : I → R}
    (primal : lp.Feasible 0 x) (dual : lp.DualFeasible y) : lp.dualObj y ≤ lp.cost x := by
  have := lp.weak_duality primal dual
  unfold dualBound at this
  grind

theorem norm1_nonneg (y : I → R) : 0 ≤ lp.norm1 y := total_nonneg fun _ _ => absv_nonneg _

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dualFeasible_iff_no_failures (y : I → R) :
    lp.DualFeasible y ↔
      (∀ i ∈ lp.rows, (lp.rowBox i).SignOk (y i)) ∧ lp.unboundedFailures y = 0 := by
  unfold DualFeasible unboundedFailures
  rw [List.countP_eq_zero]
  simp

end LP

/-! ### Margins -/

/-- `w` clears each infinite side of the box by the margin `d`. A negative `d` allows a violation of
size `-d`. A box with two finite sides puts no condition on `w`. A free box admits only `d <= 0`. -/
def Box.Margin (b : Box R) (d w : R) : Prop := (b.lo = none → w ≤ -d) ∧ (b.hi = none → d ≤ w)

instance (b : Box R) (d w : R) : Decidable (b.Margin d w) :=
  match b with
  | ⟨none, none⟩ => decidable_of_iff (w ≤ -d ∧ d ≤ w) (by simp [Box.Margin])
  | ⟨none, some _⟩ => decidable_of_iff (w ≤ -d) (by simp [Box.Margin])
  | ⟨some _, none⟩ => decidable_of_iff (d ≤ w) (by simp [Box.Margin])
  | ⟨some _, some _⟩ => .isTrue (by simp [Box.Margin])

omit [DecidableLE R] in
/-- The scalar core. `(1 - t) * err <= t * delta` cancels the violation. -/
theorem Box.margin_blend {b : Box R} {s t err delta w1 w2 : R} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (cover : s * err ≤ t * delta) (hat : b.Margin (-err) w1) (int : b.Margin delta w2) :
    b.SignOk (s * w1 + t * w2) := by
  constructor
  · intro none
    have a := OrderedRing.mul_le_mul_of_nonneg_left (hat.1 none) hs
    have b := OrderedRing.mul_le_mul_of_nonneg_left (int.1 none) ht
    grind
  · intro none
    have a := OrderedRing.mul_le_mul_of_nonneg_left (hat.2 none) hs
    have b := OrderedRing.mul_le_mul_of_nonneg_left (int.2 none) ht
    grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem Box.signOk_iff_margin (b : Box R) (w : R) : b.SignOk w ↔ b.Margin 0 w := by
  unfold SignOk Margin
  have : -(0 : R) = 0 := by grind
  rw [this]

/-- The point `s * y1 + t * y2`. -/
def mix (s t : R) (y1 y2 : I → R) : I → R := fun i => s * y1 i + t * y2 i

namespace LP
variable (lp : LP R I J)

/-- The same LP with the cost vector replaced. -/
def withCost (c : J → R) : LP R I J := { lp with c := c }

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem combine_mix (s t : R) (y1 y2 : I → R) (j : J) :
    lp.combine (mix s t y1 y2) j = s * lp.combine y1 j + t * lp.combine y2 j := by
  unfold combine
  rw [← total_lin]
  exact total_congr fun i _ => by unfold mix; grind

/-- The general lift. Take `s, t >= 0` and split the cost as `c = s * c1 + t * c2`. The points y1 and
y2 have margins against c1 and c2. The point `s * y1 + t * y2` is exactly dual feasible for `c`, and
its objective is at least the same combination of objectives. -/
theorem general_lift {s t : R} (hs : 0 ≤ s) (ht : 0 ≤ t) {c1 c2 : J → R}
    (split : ∀ j ∈ lp.cols, lp.c j = s * c1 j + t * c2 j) {y1 y2 : I → R}
    {rerr rdelta : I → R} {cerr cdelta : J → R}
    (rcover : ∀ i ∈ lp.rows, s * rerr i ≤ t * rdelta i)
    (ccover : ∀ j ∈ lp.cols, s * cerr j ≤ t * cdelta j)
    (rows1 : ∀ i ∈ lp.rows, (lp.rowBox i).Margin (-(rerr i)) (y1 i))
    (rows2 : ∀ i ∈ lp.rows, (lp.rowBox i).Margin (rdelta i) (y2 i))
    (cols1 : ∀ j ∈ lp.cols, (lp.colBox j).Margin (-(cerr j)) ((lp.withCost c1).reduced y1 j))
    (cols2 : ∀ j ∈ lp.cols, (lp.colBox j).Margin (cdelta j) ((lp.withCost c2).reduced y2 j)) :
    lp.DualFeasible (mix s t y1 y2) ∧
      s * (lp.withCost c1).dualObj y1 + t * (lp.withCost c2).dualObj y2 ≤
        lp.dualObj (mix s t y1 y2) := by
  have red : ∀ j ∈ lp.cols, lp.reduced (mix s t y1 y2) j =
      s * (lp.withCost c1).reduced y1 j + t * (lp.withCost c2).reduced y2 j := by
    intro j hj
    have h := split j hj
    have a : (lp.withCost c1).reduced y1 j = c1 j - lp.combine y1 j := rfl
    have b : (lp.withCost c2).reduced y2 j = c2 j - lp.combine y2 j := rfl
    rw [a, b, reduced, combine_mix, h]
    grind
  refine ⟨⟨fun i hi => ?_, fun j hj => ?_⟩, ?_⟩
  · exact Box.margin_blend hs ht (rcover i hi) (rows1 i hi) (rows2 i hi)
  · rw [red j hj]
    exact Box.margin_blend hs ht (ccover j hj) (cols1 j hj) (cols2 j hj)
  · have hr := total_le (s := lp.rows) fun i _ =>
      Box.val_blend (lp.rowBox i) (w1 := y1 i) (w2 := y2 i) hs ht
    have hc := total_le (s := lp.cols) (g := fun j => (lp.colBox j).val (lp.reduced (mix s t y1 y2) j))
      fun j hj => by
        have := Box.val_blend (lp.colBox j) (w1 := (lp.withCost c1).reduced y1 j)
          (w2 := (lp.withCost c2).reduced y2 j) hs ht
        rwa [← red j hj] at this
    rw [total_lin] at hr hc
    unfold dualObj
    simp only [withCost, mix] at hr hc ⊢
    grind

/-- `||(1 - t) y1 + t y2||_1 <= (1 - t) ||y1||_1 + t ||y2||_1` and its general form. -/
theorem norm1_mix {s t : R} (hs : 0 ≤ s) (ht : 0 ≤ t) (y1 y2 : I → R) :
    lp.norm1 (mix s t y1 y2) ≤ s * lp.norm1 y1 + t * lp.norm1 y2 := by
  unfold norm1
  rw [← total_lin]
  exact total_le fun i _ => absv_blend hs ht

/-! ### The interior lift -/

/-- **Theorem 2.** `yhat` may violate the infinite side of row `i` by `rerr i` and of the reduced cost
of column `j` by `cerr j`. `yint` clears them by `rdelta i` and `cdelta j`. Each `t` in [0, 1] with
`err <= t * (err + delta)` everywhere gives an exactly dual feasible blend with no unbounded failure.
The loss against `D(yhat)` is at most `t * (D(yhat) - D(yint))`. The last part says the blend prices
each eps-feasible plan. Row data `rerr = rdelta = 0` is the usual case of clipped row signs. -/
theorem interior_lift {t : R} (h0 : 0 ≤ t) (h1 : t ≤ 1) {yhat yint : I → R}
    {rerr rdelta : I → R} {cerr cdelta : J → R}
    (rcover : ∀ i ∈ lp.rows, rerr i ≤ t * (rerr i + rdelta i))
    (ccover : ∀ j ∈ lp.cols, cerr j ≤ t * (cerr j + cdelta j))
    (rhat : ∀ i ∈ lp.rows, (lp.rowBox i).Margin (-(rerr i)) (yhat i))
    (rint : ∀ i ∈ lp.rows, (lp.rowBox i).Margin (rdelta i) (yint i))
    (chat : ∀ j ∈ lp.cols, (lp.colBox j).Margin (-(cerr j)) (lp.reduced yhat j))
    (cint : ∀ j ∈ lp.cols, (lp.colBox j).Margin (cdelta j) (lp.reduced yint j)) :
    lp.DualFeasible (mix (1 - t) t yhat yint) ∧
    lp.unboundedFailures (mix (1 - t) t yhat yint) = 0 ∧
    lp.dualObj yhat - lp.dualObj (mix (1 - t) t yhat yint) ≤
      t * (lp.dualObj yhat - lp.dualObj yint) ∧
    ∀ eps x, lp.Feasible eps x → lp.dualBound eps (mix (1 - t) t yhat yint) ≤ lp.cost x := by
  have main := lp.general_lift (s := 1 - t) (t := t) (c1 := lp.c) (c2 := lp.c) (by grind) h0
    (fun j _ => by grind) (fun i hi => by have := rcover i hi; grind)
    (fun j hj => by have := ccover j hj; grind) rhat rint chat cint
  refine ⟨main.1, ((lp.dualFeasible_iff_no_failures _).mp main.1).2, ?_,
    fun eps x hx => lp.weak_duality hx main.1⟩
  have := main.2
  have e : lp.withCost lp.c = lp := rfl
  rw [e] at this
  grind

/-- The widened bound `D_eps` has the same loss estimate for `eps >= 0`. -/
theorem interior_lift_bound {t eps : R} (h0 : 0 ≤ t) (h1 : t ≤ 1) (he : 0 ≤ eps)
    {yhat yint : I → R}
    (loss : lp.dualObj yhat - lp.dualObj (mix (1 - t) t yhat yint) ≤
      t * (lp.dualObj yhat - lp.dualObj yint)) :
    lp.dualBound eps yhat - lp.dualBound eps (mix (1 - t) t yhat yint) ≤
      t * (lp.dualBound eps yhat - lp.dualBound eps yint) := by
  have n := OrderedRing.mul_le_mul_of_nonneg_left
    (lp.norm1_mix (s := 1 - t) (t := t) (by grind) h0 yhat yint) he
  unfold dualBound
  grind

/-- Dual feasible points are closed under convex combination. -/
theorem dualFeasible_convex {t : R} (h0 : 0 ≤ t) (h1 : t ≤ 1) {y1 y2 : I → R}
    (d1 : lp.DualFeasible y1) (d2 : lp.DualFeasible y2) :
    lp.DualFeasible (mix (1 - t) t y1 y2) := by
  have z : -(0 : R) = 0 := by grind
  refine (lp.interior_lift h0 h1 (rerr := fun _ => 0) (rdelta := fun _ => 0) (cerr := fun _ => 0)
    (cdelta := fun _ => 0) (fun _ _ => by grind) (fun _ _ => by grind) ?_ ?_ ?_ ?_).1
  · intro i hi; simp only [z]; exact (Box.signOk_iff_margin _ _).mp (d1.1 i hi)
  · intro i hi; exact (Box.signOk_iff_margin _ _).mp (d2.1 i hi)
  · intro j hj; simp only [z]; exact (Box.signOk_iff_margin _ _).mp (d1.2 j hj)
  · intro j hj; exact (Box.signOk_iff_margin _ _).mp (d2.2 j hj)

/-- **Ray form.** `ray` is an interior direction of the homogeneous dual (cost 0): its reduced cost
`-(A^T ray)_j` clears infinite sides by `cdelta j`. Each step `t >= 0` with `err <= t * delta` repairs
`yhat`. The objective changes by at least `t` times the homogeneous objective of the ray. -/
theorem ray_lift {t : R} (h0 : 0 ≤ t) {yhat ray : I → R}
    {rerr rdelta : I → R} {cerr cdelta : J → R}
    (rcover : ∀ i ∈ lp.rows, rerr i ≤ t * rdelta i)
    (ccover : ∀ j ∈ lp.cols, cerr j ≤ t * cdelta j)
    (rhat : ∀ i ∈ lp.rows, (lp.rowBox i).Margin (-(rerr i)) (yhat i))
    (rray : ∀ i ∈ lp.rows, (lp.rowBox i).Margin (rdelta i) (ray i))
    (chat : ∀ j ∈ lp.cols, (lp.colBox j).Margin (-(cerr j)) (lp.reduced yhat j))
    (cray : ∀ j ∈ lp.cols,
      (lp.colBox j).Margin (cdelta j) ((lp.withCost fun _ => 0).reduced ray j)) :
    lp.DualFeasible (mix 1 t yhat ray) ∧
    lp.dualObj yhat + t * (lp.withCost fun _ => 0).dualObj ray ≤ lp.dualObj (mix 1 t yhat ray) := by
  have main := lp.general_lift (s := 1) (t := t) (c1 := lp.c) (c2 := fun _ => 0)
    (by have := OrderedRing.zero_lt_one (R := R); grind) h0
    (fun j _ => by grind) (fun i hi => by have := rcover i hi; grind)
    (fun j hj => by have := ccover j hj; grind) rhat rray chat cray
  refine ⟨main.1, ?_⟩
  have := main.2
  have e : lp.withCost lp.c = lp := rfl
  rw [e] at this
  grind

end LP
end Ring

/-! ### The least admissible blend weight -/
section Field
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

/-- `max_j err_j / (err_j + delta_j)`, and 0 for the empty list. -/
def tstar (s : List J) (err delta : J → R) : R :=
  s.foldr (fun j m => if m ≤ err j / (err j + delta j) then err j / (err j + delta j) else m) 0

theorem tstar_nonneg (s : List J) (err delta : J → R) : 0 ≤ tstar s err delta := by
  induction s with
  | nil => simp only [tstar, List.foldr_nil]; grind
  | cons j s ih =>
    simp only [tstar, List.foldr_cons] at ih ⊢
    split <;> grind

omit [DecidableLE R] in
theorem ratio_spec {e d : R} (he : 0 ≤ e) (hd : 0 ≤ d) (ok : e = 0 ∨ 0 < d) :
    e / (e + d) < 1 ∧ ∀ t, 0 ≤ t → (e / (e + d) ≤ t ↔ e ≤ t * (e + d)) := by
  have one := OrderedRing.zero_lt_one (R := R)
  by_cases h : e = 0
  · subst h
    have z : (0 : R) / (0 + d) = 0 := by rw [Field.div_eq_mul_inv]; grind
    rw [z]
    refine ⟨one, fun t ht => ⟨fun _ => ?_, fun _ => ht⟩⟩
    have := OrderedRing.mul_nonneg ht hd
    grind
  · have pos : 0 < e + d := by grind
    exact ⟨(div_lt_iff pos).mpr (by grind), fun t _ => div_le_iff pos⟩

/-- `tstar` is in [0, 1), it satisfies each cover condition of `interior_lift`, and every other
admissible weight is at least as large. Any rounded-up weight in [tstar, 1] is also admissible. An
entry needs a positive slack only where it has a violation. -/
theorem tstar_spec {s : List J} {err delta : J → R} (he : ∀ j ∈ s, 0 ≤ err j)
    (hd : ∀ j ∈ s, 0 ≤ delta j) (ok : ∀ j ∈ s, err j = 0 ∨ 0 < delta j) :
    0 ≤ tstar s err delta ∧ tstar s err delta < 1 ∧
    (∀ t, tstar s err delta ≤ t → ∀ j ∈ s, err j ≤ t * (err j + delta j)) ∧
    ∀ t, 0 ≤ t → (∀ j ∈ s, err j ≤ t * (err j + delta j)) → tstar s err delta ≤ t := by
  refine ⟨tstar_nonneg s err delta, ?_⟩
  induction s with
  | nil =>
    have := OrderedRing.zero_lt_one (R := R)
    simp [tstar, this]
  | cons j s ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun a h => he a (by simp [h])) (fun a h => hd a (by simp [h]))
      (fun a h => ok a (by simp [h]))
    obtain ⟨r1, r2⟩ := ratio_spec (he j (by simp)) (hd j (by simp)) (ok j (by simp))
    have pos := tstar_nonneg s err delta
    have step : tstar (j :: s) err delta =
      if tstar s err delta ≤ err j / (err j + delta j) then err j / (err j + delta j)
      else tstar s err delta := rfl
    rw [step]
    refine ⟨by split <;> assumption, fun t ht => ?_, fun t h0 ht => ?_⟩
    · have a : err j / (err j + delta j) ≤ t := by split at ht <;> grind
      have b : tstar s err delta ≤ t := by split at ht <;> grind
      intro a' h
      rcases List.mem_cons.mp h with rfl | h
      · exact (r2 t (by grind)).mp a
      · exact i2 t b a' h
    · have a := (r2 t h0).mpr (ht j (by simp))
      have b := i3 t h0 fun a h => ht a (by simp [h])
      split <;> assumption

/-- The rows and columns of an LP in one list. -/
def LP.sides (lp : LP R I J) : List (I ⊕ J) := lp.rows.map .inl ++ lp.cols.map .inr

/-- **Theorem 2 with the weight chosen.** An interior point that has a positive slack wherever `yhat`
has a violation always repairs `yhat`. The weight is `tstar`, it is below 1, and the loss is at most
`tstar * (D(yhat) - D(yint))`. -/
theorem LP.universal_lift (lp : LP R I J) {yhat yint : I → R}
    {rerr rdelta : I → R} {cerr cdelta : J → R}
    (re : ∀ i ∈ lp.rows, 0 ≤ rerr i) (rd : ∀ i ∈ lp.rows, 0 ≤ rdelta i)
    (ro : ∀ i ∈ lp.rows, rerr i = 0 ∨ 0 < rdelta i)
    (ce : ∀ j ∈ lp.cols, 0 ≤ cerr j) (cd : ∀ j ∈ lp.cols, 0 ≤ cdelta j)
    (co : ∀ j ∈ lp.cols, cerr j = 0 ∨ 0 < cdelta j)
    (rhat : ∀ i ∈ lp.rows, (lp.rowBox i).Margin (-(rerr i)) (yhat i))
    (rint : ∀ i ∈ lp.rows, (lp.rowBox i).Margin (rdelta i) (yint i))
    (chat : ∀ j ∈ lp.cols, (lp.colBox j).Margin (-(cerr j)) (lp.reduced yhat j))
    (cint : ∀ j ∈ lp.cols, (lp.colBox j).Margin (cdelta j) (lp.reduced yint j)) :
    let t := tstar lp.sides (Sum.elim rerr cerr) (Sum.elim rdelta cdelta)
    0 ≤ t ∧ t < 1 ∧ lp.DualFeasible (mix (1 - t) t yhat yint) ∧
      lp.unboundedFailures (mix (1 - t) t yhat yint) = 0 ∧
      lp.dualObj yhat - lp.dualObj (mix (1 - t) t yhat yint) ≤
        t * (lp.dualObj yhat - lp.dualObj yint) := by
  intro t
  have all : ∀ {p : I ⊕ J → Prop}, (∀ i ∈ lp.rows, p (.inl i)) → (∀ j ∈ lp.cols, p (.inr j)) →
      ∀ e ∈ lp.sides, p e := by
    intro p a b e he
    simp only [sides, List.mem_append, List.mem_map] at he
    rcases he with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · exact a i hi
    · exact b j hj
  obtain ⟨h0, h1, cover, _⟩ := tstar_spec (s := lp.sides) (err := Sum.elim rerr cerr)
    (delta := Sum.elim rdelta cdelta) (all re ce) (all rd cd) (all ro co)
  have c := cover t (by grind)
  have m := lp.interior_lift h0 (by grind)
    (fun i hi => c (.inl i) (by simp [sides, hi])) (fun j hj => c (.inr j) (by simp [sides, hj]))
    rhat rint chat cint
  exact ⟨h0, h1, m.1, m.2.1, m.2.2.1⟩

end Field

/-! ### Why the convention for `D(y_hat)` matters -/

/-- min x subject to x = -2 (row) and x <= -1 (column with no lower bound). -/
def dropLP : LP Rat Unit Unit where
  rows := [()]
  cols := [()]
  A _ _ := 1
  c _ := 1
  rowBox _ := ⟨some (-2), some (-2)⟩
  colBox _ := ⟨none, some (-1)⟩

/-- `yhat = 0` violates the infinite side by 1 and `yint = 2` clears it by 1, so `t = 1/2` lifts.
If the failing column counts 0, then `D(yhat) = 0`, and the actual loss 2 exceeds
`t * (0 - D(yint)) = 3/2`. With `dualObj` the loss is 1 and the bound is 1. -/
theorem drop_convention_fails :
    dropLP.reduced (fun _ => 0) () = 1 ∧ dropLP.reduced (fun _ => 2) () = -1 ∧
    dropLP.DualFeasible (mix (1 - 1/2) (1/2) (fun _ => 0) (fun _ => 2)) ∧
    ¬(0 - dropLP.dualObj (mix (1 - 1/2) (1/2) (fun _ => 0) (fun _ => 2)) ≤
        1/2 * (0 - dropLP.dualObj (fun _ => 2))) ∧
    dropLP.dualObj (fun _ => 0) - dropLP.dualObj (mix (1 - 1/2) (1/2) (fun _ => 0) (fun _ => 2)) ≤
        1/2 * (dropLP.dualObj (fun _ => 0) - dropLP.dualObj (fun _ => 2)) := by
  decide +kernel

end GeneralLP
