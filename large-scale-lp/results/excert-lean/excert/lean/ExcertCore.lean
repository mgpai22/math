import Init

/- Exact LP certificates over the rationals.

     minimize off + sum_j c_j x_j  subject to  lo_i <= row_i x <= hi_i,  l_j <= x_j <= u_j.

   A linear form is a list of (column, coefficient). `none` is an infinite side. Nothing here depends on a particular model.
   `../py/excert_lean.py` copies the parts between the PART lines that a certificate needs, appends the data, and ends with
   `decide +kernel`.

     PART base     the LP, unbounded LPs
     PART lists    a checker for models that are written as lists. It suits LPs with up to a few hundred entries
     PART packed   a checker for models that are packed into numbers and cut into groups. It suits LPs with millions of entries -/
namespace Excert

-- PART base

abbrev Form := List (Nat × Rat)

/-- The value of a form at the point `x`. -/
def ev : Form → (Nat → Rat) → Rat
  | [], _ => 0
  | (j, a) :: f, x => a * x j + ev f x

structure Side where
  lo : Option Rat
  hi : Option Rat

/-- `v` lies between the sides after each finite side moves outward by `e`. -/
def Side.Within (s : Side) (e v : Rat) : Prop :=
  (∀ l, s.lo = some l → l - e ≤ v) ∧ (∀ h, s.hi = some h → v ≤ h + e)

structure LP where
  off : Rat
  cost : Form
  rows : List (Side × Form)
  bounds : List (Nat × Side)

def LP.obj (p : LP) (x : Nat → Rat) : Rat := p.off + ev p.cost x

/-- Every row moved outward by `e`. The column bounds stay exact. -/
def LP.Feasible (p : LP) (e : Rat) (x : Nat → Rat) : Prop :=
  (∀ r ∈ p.rows, r.1.Within e (ev r.2 x)) ∧ ∀ b ∈ p.bounds, b.2.Within 0 (x b.1)

/-! ### Unbounded LPs -/

theorem ev_line (f : Form) (x d : Nat → Rat) (t : Rat) :
    ev f (fun j => x j + t * d j) = ev f x + t * ev f d := by
  induction f with
  | nil => simp only [ev]; grind
  | cons a f ih => simp only [ev, ih]; grind

/-- `v` is a direction in which the sides never end. -/
def Side.Cone (s : Side) (v : Rat) : Prop := (s.lo ≠ none → 0 ≤ v) ∧ (s.hi ≠ none → v ≤ 0)

/-- `d` lies in the recession cone of the rows and of the column bounds. -/
def LP.Recession (p : LP) (d : Nat → Rat) : Prop :=
  (∀ r ∈ p.rows, r.1.Cone (ev r.2 d)) ∧ ∀ b ∈ p.bounds, b.2.Cone (d b.1)

theorem Side.Within.move {s : Side} {e v w t : Rat} (h : s.Within e v) (c : s.Cone w) (ht : 0 ≤ t) :
    s.Within e (v + t * w) := by
  constructor
  · intro l hl
    have a := h.1 l hl
    have b := Rat.mul_nonneg ht (c.1 (by simp [hl]))
    grind
  · intro u hu
    have a := h.2 u hu
    have b := Rat.mul_nonneg ht (show 0 ≤ -w by have := c.2 (by simp [hu]); grind)
    grind

/-- **Unbounded LP.** A plan and a recession direction of negative cost give plans below every number. -/
theorem LP.unbounded {p : LP} {e : Rat} {x d : Nat → Rat} (plan : p.Feasible e x)
    (ray : p.Recession d) (neg : ev p.cost d < 0) (B : Rat) :
    ∃ z, p.Feasible e z ∧ p.obj z < B := by
  have key : ∃ t : Rat, 0 ≤ t ∧ p.obj x + t * ev p.cost d < B := by
    by_cases h : p.obj x < B
    · exact ⟨0, by grind, by grind⟩
    · refine ⟨(p.obj x - B + 1) / (-ev p.cost d), ?_, ?_⟩
      · rw [Rat.div_def]
        exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
      · have : (p.obj x - B + 1) / (-ev p.cost d) * ev p.cost d = -(p.obj x - B + 1) := by grind
        grind
  obtain ⟨t, ht, hb⟩ := key
  refine ⟨fun j => x j + t * d j, ⟨fun r hr => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [ev_line]; exact (plan.1 r hr).move (ray.1 r hr) ht
  · exact (plan.2 b hb).move (ray.2 b hb) ht
  · unfold LP.obj at *; rw [ev_line]; grind

/-- A plan for one widening is a plan for every larger one. -/
theorem LP.Feasible.mono {p : LP} {e e' : Rat} {x : Nat → Rat} (h : p.Feasible e x) (le : e ≤ e') :
    p.Feasible e' x :=
  ⟨fun r hr => ⟨fun l hl => by have := (h.1 r hr).1 l hl; grind,
    fun u hu => by have := (h.1 r hr).2 u hu; grind⟩, h.2⟩

/-! ### Numbers that another program verified -/

/-- A gap between verified numbers bounds the gap between plans. -/
theorem gap_of_numbers {X : Type} {Feasible : X → Prop} {cost : X → Rat} {best : X} {P D N t : Rat} (hN : 0 < N)
    (upper : cost best ≤ P) (lower : ∀ z, Feasible z → D ≤ cost z) (gap : (P - D) / N ≤ t) (z : X) (h : Feasible z) :
    (cost best - cost z) / N ≤ t := by
  have a := Rat.mul_le_mul_of_nonneg_right (show cost best - cost z ≤ P - D by have := lower z h; grind)
    (Rat.le_of_lt (Rat.inv_pos.mpr hN))
  rw [Rat.div_def] at gap ⊢
  exact Rat.le_trans a gap

/-- Verified Farkas numbers refute every widening below `eps`. -/
theorem infeasible_of_numbers {X : Type} {Feasible : Rat → X → Prop} {low up n eps : Rat} (hn : 0 < n)
    (he : eps * n = low - up) (farkas : ∀ e z, Feasible e z → low - e * n ≤ up) {e : Rat} (h : e < eps) (z : X) :
    ¬Feasible e z := by
  intro hz
  have a := farkas e z hz
  have b := Rat.mul_pos (show 0 < eps - e by grind) hn
  grind

/-- Verified numbers for a plan and a ray show that the cost has no lower bound. -/
theorem LP.unbounded_of_numbers {p : LP} {e s : Rat} {x d : Nat → Rat} (hs : s < 0) (plan : p.Feasible e x)
    (ray : p.Recession d) (cost : ev p.cost d ≤ s) (B : Rat) : ∃ z, p.Feasible e z ∧ p.obj z < B :=
  LP.unbounded plan ray (by grind) B

-- PART lists

/-- Merge of two forms. The fuel only bounds the recursion: any value gives a correct sum. -/
def add : Nat → Form → Form → Form
  | 0, f, g => f ++ g
  | _ + 1, [], g => g
  | _ + 1, f, [] => f
  | n + 1, (i, a) :: f, (j, b) :: g =>
    if i < j then (i, a) :: add n f ((j, b) :: g)
    else if j < i then (j, b) :: add n ((i, a) :: f) g
    else if a + b = 0 then add n f g else (i, a + b) :: add n f g

def smul (k : Rat) (f : Form) : Form := f.map fun e => (e.1, k * e.2)

/-- A lower bound for `w * v` over all `v` within the sides. `none` when the needed side is infinite. -/
def Side.val (s : Side) (e w : Rat) : Option Rat :=
  if w = 0 then some 0
  else if 0 < w then s.lo.map fun l => w * (l - e)
  else s.hi.map fun h => w * (h + e)

theorem ev_append (f g : Form) (x) : ev (f ++ g) x = ev f x + ev g x := by
  induction f with
  | nil => simp [ev, Rat.zero_add]
  | cons a f ih => simp only [List.cons_append, ev, ih, Rat.add_assoc]

theorem ev_smul (k : Rat) (f : Form) (x) : ev (smul k f) x = k * ev f x := by
  induction f with
  | nil => simp [smul, ev]
  | cons a f ih => simp only [smul, List.map_cons, ev] at *; rw [ih]; grind

theorem ev_add (n : Nat) (f g : Form) (x) : ev (add n f g) x = ev f x + ev g x := by
  induction n generalizing f g with
  | zero => exact ev_append f g x
  | succ n ih =>
    match f, g with
    | [], g => simp [add, ev, Rat.zero_add]
    | a :: f, [] => simp [add, ev, Rat.add_zero]
    | (i, a) :: f, (j, b) :: g =>
      simp only [add]
      split
      · simp only [ev, ih]; grind
      · split
        · simp only [ev, ih]; grind
        · have : i = j := by omega
          subst this
          split
          · simp only [ev, ih]; grind
          · simp only [ev, ih]; grind

theorem Side.val_le {s : Side} {e w v b : Rat} (h : s.Within e v) (hb : s.val e w = some b) :
    b ≤ w * v := by
  unfold Side.val at hb
  split at hb
  · grind
  · split at hb
    · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact Rat.mul_le_mul_of_nonneg_left (h.1 l hl) (by grind)
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hb
      have := Rat.mul_le_mul_of_nonneg_left (h.2 u hu) (show 0 ≤ -w by grind)
      grind

/-- Priced rows, folded in a balanced tree: (lower bound for sum y_i row_i x, the form sum y_i row_i). -/
def fold (e : Rat) : Nat → List (Rat × Side × Form) → Option (Rat × Form)
  | _, [] => some (0, [])
  | _, [(y, s, f)] => (s.val e y).map fun b => (b, smul y f)
  | 0, _ => none
  | n + 1, l =>
    let k := l.length / 2
    match fold e n (l.take k), fold e n (l.drop k) with
    | some (a, f), some (b, g) => some (a + b, add (f.length + g.length) f g)
    | _, _ => none

theorem fold_le {e : Rat} {x : Nat → Rat} : ∀ (n) (l : List (Rat × Side × Form)) (b f),
    (∀ r ∈ l, r.2.1.Within e (ev r.2.2 x)) → fold e n l = some (b, f) → b ≤ ev f x := by
  intro n
  induction n with
  | zero =>
    intro l b f h eq
    match l with
    | [] => simp [fold] at eq; obtain ⟨rfl, rfl⟩ := eq; simp [ev]
    | [(y, s, g)] =>
      simp only [fold, Option.map_eq_some_iff] at eq
      obtain ⟨c, hc, eq⟩ := eq; cases eq
      rw [ev_smul]; exact Side.val_le (h (y, s, g) (by simp)) hc
    | _ :: _ :: _ => simp [fold] at eq
  | succ n ih =>
    intro l b f h eq
    match l with
    | [] => simp [fold] at eq; obtain ⟨rfl, rfl⟩ := eq; simp [ev]
    | [(y, s, g)] =>
      simp only [fold, Option.map_eq_some_iff] at eq
      obtain ⟨c, hc, eq⟩ := eq; cases eq
      rw [ev_smul]; exact Side.val_le (h (y, s, g) (by simp)) hc
    | r :: t :: l =>
      simp only [fold] at eq
      split at eq
      · rename_i a f' b' g' h1 h2
        cases eq
        have a1 := ih _ _ _ (fun r hr => h r (List.mem_of_mem_take hr)) h1
        have a2 := ih _ _ _ (fun r hr => h r (List.mem_of_mem_drop hr)) h2
        rw [ev_add]; grind
      · cases eq

/-- Lower bound for a sorted form over the column bounds. Both lists run in increasing column order. -/
def box : Nat → Form → List (Nat × Side) → Option Rat
  | _, [], _ => some 0
  | 0, _, _ => none
  | _ + 1, _ :: _, [] => none
  | n + 1, (j, a) :: f, (k, s) :: b =>
    if j = k then
      match s.val 0 a, box n f b with
      | some u, some v => some (u + v)
      | _, _ => none
    else box n ((j, a) :: f) b

theorem box_le {x : Nat → Rat} : ∀ (n) (f : Form) (b v),
    (∀ c ∈ b, c.2.Within 0 (x c.1)) → box n f b = some v → v ≤ ev f x := by
  intro n
  induction n with
  | zero => intro f b v h eq; cases f <;> simp [box] at eq; subst eq; simp [ev]
  | succ n ih =>
    intro f b v h eq
    match f, b with
    | [], _ => simp [box] at eq; subst eq; simp [ev]
    | _ :: _, [] => simp [box] at eq
    | (j, a) :: f, (k, s) :: b =>
      simp only [box] at eq
      split at eq
      · subst_vars
        split at eq
        · rename_i u w hu hw
          cases eq
          have a1 := Side.val_le (h (k, s) (by simp)) hu
          have a2 := ih _ _ _ (fun c hc => h c (by simp [hc])) hw
          simp only [ev]; grind
        · cases eq
      · exact ih _ _ _ (fun c hc => h c (by simp [hc])) eq

/-- The exact dual value of the prices `y` at widening `e`, or `none` when a sign condition fails. -/
def LP.dual (p : LP) (e : Rat) (y : List Rat) : Option Rat :=
  match fold e 64 ((y.zip p.rows).filter fun t => t.1 ≠ 0) with
  | none => none
  | some (b, f) =>
    let r := add (p.cost.length + f.length) p.cost (smul (-1) f)
    match box (r.length + p.bounds.length) r p.bounds with
    | none => none
    | some v => some (p.off + (b + v))

theorem LP.dual_le {p : LP} {e : Rat} {y : List Rat} {d : Rat} (h : p.dual e y = some d)
    {x : Nat → Rat} (hx : p.Feasible e x) : d ≤ p.obj x := by
  unfold LP.dual at h
  split at h
  · cases h
  · rename_i b f hf
    simp only at h
    split at h
    · cases h
    · rename_i v hv
      cases h
      have a1 := fold_le (x := x) _ _ _ _ (fun r hr => by
        have := (List.of_mem_zip (List.mem_filter.mp hr).1).2
        exact hx.1 _ this) hf
      have a2 := box_le _ _ _ _ hx.2 hv
      rw [ev_add, ev_smul] at a2
      unfold LP.obj; grind

/-- A positive dual value of the zero objective refutes feasibility at widening `e` (Farkas). -/
theorem LP.infeasible {p : LP} {e d : Rat} {y : List Rat}
    (h : LP.dual { p with off := 0, cost := [] } e y = some d) (pos : 0 < d) (x : Nat → Rat) :
    ¬p.Feasible e x := fun hx => by
  have := LP.dual_le (p := { p with off := 0, cost := [] }) h (x := x) hx
  simp only [LP.obj, ev] at this; grind

/-! ### Plans. Values sit in a binary tree, so a lookup costs log n. -/

inductive Tree where
  | nil
  | node (v : Rat) (l r : Tree)

def Tree.get : Tree → Nat → Nat → Rat
  | .nil, _, _ => 0
  | .node v _ _, 0, _ => v
  | .node v l r, n + 1, j =>
    if j = 0 then v else if j % 2 = 1 then l.get n ((j - 1) / 2) else r.get n ((j - 1) / 2)

def Side.ok (s : Side) (e v : Rat) : Bool :=
  (match s.lo with | none => true | some l => decide (l - e ≤ v)) &&
    (match s.hi with | none => true | some h => decide (v ≤ h + e))

theorem Side.ok_within {s : Side} {e v : Rat} (h : s.ok e v = true) : s.Within e v := by
  obtain ⟨lo, hi⟩ := s
  simp only [Side.ok, Bool.and_eq_true] at h
  constructor
  · intro l hl; simp only at hl; subst hl; simpa using h.1
  · intro u hu; simp only at hu; subst hu; simpa using h.2

def LP.check (p : LP) (e : Rat) (x : Nat → Rat) : Bool :=
  p.rows.all (fun r => r.1.ok e (ev r.2 x)) && p.bounds.all fun b => b.2.ok 0 (x b.1)

theorem LP.check_feasible {p : LP} {e : Rat} {x} (h : p.check e x = true) : p.Feasible e x := by
  simp only [LP.check, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun r hr => Side.ok_within (h.1 r hr), fun b hb => Side.ok_within (h.2 b hb)⟩

-- PART packed

/-! ### Models that are packed into numbers

   An LP with many entries is stored as numbers that hold many fields of a fixed width. `Model.toLP` states which LP the numbers
   mean. The kernel reads a field with a shift and a remainder on GMP numbers. The rows and the columns are cut into groups of a
   few thousand entries. Every test of a group is a theorem of its own, so the kernel drops its caches after each group, and its
   memory does not grow with the model. -/

noncomputable def sel {α : Type} (b : Bool) (t e : α) : α := Bool.rec e t b
@[simp] theorem sel_true {α} (t e : α) : sel true t e = t := rfl
@[simp] theorem sel_false {α} (t e : α) : sel false t e = e := rfl
theorem sel_and {b c : Bool} (h : sel b c false = true) : b = true ∧ c = true := by cases b <;> simp_all

noncomputable def drop {α : Type} (T : List α) (c : Nat) : List α :=
  Nat.rec T (fun _ ih => List.rec [] (fun _ t _ => t) ih) c
noncomputable def nth {α : Type} (d : α) (T : List α) (c : Nat) : α := List.rec d (fun a _ _ => a) (drop T c)

theorem drop_eq {α : Type} (T : List α) (c : Nat) : drop T c = T.drop c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show (List.rec [] (fun _ t _ => t) (drop T c) : List α) = _
    rw [ih, ← List.tail_drop]
    cases T.drop c <;> rfl
theorem nth_eq {α : Type} (d : α) (T : List α) (c : Nat) : nth d T c = T.getD c d := by
  unfold nth
  rw [drop_eq, List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases T.drop c <;> rfl

/-- `f 0 + ... + f (k - 1)` -/
noncomputable def sumN (f : Nat → Nat) (k : Nat) : Nat := Nat.rec 0 (fun t ih => Nat.add ih (f t)) k
/-- `f t` holds for every `t < k`. -/
noncomputable def allN (f : Nat → Bool) (k : Nat) : Bool := Nat.rec true (fun t ih => Bool.rec false ih (f t)) k

theorem allN_spec {f : Nat → Bool} {k : Nat} (h : allN f k = true) : ∀ t, t < k → f t = true := by
  induction k with
  | zero => intro t ht; omega
  | succ k ih =>
    have h : (sel (f k) (allN f k) false) = true := h
    obtain ⟨a, b⟩ := sel_and h
    intro t ht
    by_cases e : t = k
    · rw [e]; exact a
    · exact ih b t (by omega)

/-- The sum over a list. -/
def natL {α : Type} (L : List α) (f : α → Nat) : Nat := L.foldr (fun V s => f V + s) 0
@[simp] theorem natL_nil {α : Type} (f : α → Nat) : natL [] f = 0 := rfl
@[simp] theorem natL_cons {α : Type} (V : α) (L f) : natL (V :: L) f = f V + natL L f := rfl
theorem natL_append {α : Type} (L K : List α) (f) : natL (L ++ K) f = natL L f + natL K f := by
  induction L with
  | nil => simp
  | cons V L ih => simp only [List.cons_append, natL_cons, ih]; omega
theorem natL_map {α β : Type} (L : List α) (g : α → β) (f : β → Nat) : natL (L.map g) f = natL L (fun V => f (g V)) := by
  induction L with
  | nil => rfl
  | cons V L ih => simp only [List.map_cons, natL_cons, ih]
theorem natL_congr {α : Type} {L : List α} {f g : α → Nat} (h : ∀ V ∈ L, f V = g V) : natL L f = natL L g := by
  induction L with
  | nil => rfl
  | cons V L ih => rw [natL_cons, natL_cons, h V (by simp), ih fun W hW => h W (by simp [hW])]
theorem sumN_eq (f : Nat → Nat) (k : Nat) : sumN f k = natL (List.range k) f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show sumN f k + f k = _
    rw [List.range_succ, natL_append, ih]; rfl

/-- `|a| * |b|` for signed numbers. -/
noncomputable def mag (a b : Nat) : Nat := Nat.mul (Nat.shiftRight a (nat_lit 1)) (Nat.shiftRight b (nat_lit 1))
/-- 1 if the product is negative. -/
noncomputable def sgn (a b : Nat) : Nat := Nat.mod (Nat.add a b) (nat_lit 2)

theorem lane_split {α : Type} (W k : Nat) (v l : α → Nat) (L : List α) : ∃ A B q,
    natL L (fun V => v V * 2 ^ (W * l V)) = A + natL L (fun V => if l V = k then v V else 0) * 2 ^ (W * k) + B * (2 ^ (W * k) * 2 ^ W) ∧
    A * 2 ^ W ≤ q * 2 ^ (W * k) ∧ q + natL L (fun V => if l V = k then v V else 0) ≤ natL L v := by
  induction L with
  | nil => exact ⟨0, 0, 0, by simp, by simp, by simp⟩
  | cons V L ih =>
    obtain ⟨A, B, q, e, h1, h2⟩ := ih
    simp only [natL_cons]
    rcases Nat.lt_trichotomy (l V) k with h | h | h
    · refine ⟨A + v V * 2 ^ (W * l V), B, q + v V, ?_, ?_, ?_⟩
      · rw [e, ite_eq_right (by omega)]; simp only [Nat.zero_add]; omega
      · rw [Nat.add_mul, Nat.add_mul]
        refine Nat.add_le_add h1 ?_
        rw [Nat.mul_assoc, ← Nat.pow_add]
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
      · rw [ite_eq_right (by omega)]; omega
    · refine ⟨A, B, q, ?_, h1, ?_⟩
      · rw [e, ite_eq_left h, h, Nat.add_mul]; omega
      · rw [ite_eq_left h]; omega
    · refine ⟨A, B + v V * 2 ^ (W * (l V - k - 1)), q, ?_, h1, ?_⟩
      · rw [e, ite_eq_right (by omega), Nat.zero_add, Nat.add_mul, Nat.mul_assoc (v V), ← Nat.pow_add, ← Nat.pow_add,
          show W * (l V - k - 1) + (W * k + W) = W * l V by
            rw [← Nat.mul_succ, ← Nat.mul_add]; congr 1; omega]
        omega
      · rw [ite_eq_right (by omega)]; omega

/-- Lane `k` of a number with lanes of `W` bits -/
noncomputable def lane (W T k : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul W k)) (Nat.pow (nat_lit 2) W)

theorem lane_spec {α : Type} {W : Nat} {v l : α → Nat} {L : List α} (k : Nat) (h : natL L v < 2 ^ W) :
    lane W (natL L fun V => v V * 2 ^ (W * l V)) k = natL L (fun V => if l V = k then v V else 0) := by
  obtain ⟨A, B, q, e, h1, h2⟩ := lane_split W k v l L
  show (natL L fun V => v V * 2 ^ (W * l V)) >>> (W * k) % 2 ^ W = _
  rw [e, Nat.shiftRight_eq_div_pow]
  have hp : 0 < 2 ^ (W * k) := Nat.pow_pos (by omega)
  have hw : 0 < 2 ^ W := Nat.pow_pos (by omega)
  have hA : A < 2 ^ (W * k) := by
    have : A * 2 ^ W < 2 ^ (W * k) * 2 ^ W := by
      refine Nat.lt_of_le_of_lt h1 ?_
      rw [Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hp
    exact Nat.lt_of_mul_lt_mul_right this
  generalize natL L (fun V => if l V = k then v V else 0) = p at *
  have : A + p * 2 ^ (W * k) + B * (2 ^ (W * k) * 2 ^ W) = A + 2 ^ (W * k) * (p + B * 2 ^ W) := by
    rw [Nat.mul_add, Nat.mul_comm p, ← Nat.mul_assoc B, Nat.mul_comm B, Nat.mul_assoc (2 ^ (W * k)) B]; omega
  rw [this, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hA, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- The low `w` bits of `N`. -/
def low (w N : Nat) : Nat := N % 2 ^ w

/-- A signed number: bit 0 is the sign. -/
def num (f : Nat) : Rat := if f % 2 = 0 then ((f / 2 : Nat) : Rat) else -((f / 2 : Nat) : Rat)

/-- An optional signed number: bit 0 is set when there is one. -/
def opt (f : Nat) : Option Rat := if f % 2 = 0 then none else some (num (f / 2))

/-- A chunk is a number that holds fields. Its low 16 bits count them. -/
def cnt (N : Nat) : Nat := N % 65536
/-- Field `t` of `w` bits. -/
def fld (w N t : Nat) : Nat := N / 2 ^ (16 + w * t) % 2 ^ w
def fields (w N : Nat) : List Nat := (List.range (cnt N)).map (fld w N)
def unpack (w : Nat) (c : List Nat) : List Nat := c.flatMap (fields w)

/-- Some consecutive rows: their sides, and all their entries. -/
structure RowBlock where
  sides : Nat
  entries : List Nat

structure Model where
  /-- bits of a coefficient, of the number of a row in its block, of an entry (column, row, coefficient from the top) -/
  wa : Nat
  wi : Nat
  wv : Nat
  /-- bits of a row side, of a column bound, of a column record (cost, upper bound, lower bound from the top) -/
  ws : Nat
  wb : Nat
  wc : Nat
  /-- denominators of coefficients, costs, row sides and column bounds -/
  da : Nat
  dc : Nat
  ds : Nat
  db : Nat
  off : Rat
  rows : List RowBlock
  cols : List Nat

/-- Lower side in the low `w` bits, upper side above them, both over the denominator `d`. -/
def sideOf (w d s : Nat) : Side := ⟨(opt (low w s)).map (· / (d : Rat)), (opt (low w (s / 2 ^ w))).map (· / (d : Rat))⟩

namespace Model
variable (M : Model)

def coef (V : Nat) : Nat := low M.wa V
def row (V : Nat) : Nat := low M.wi (V / 2 ^ M.wa)
def col (V : Nat) : Nat := V / 2 ^ (M.wa + M.wi)
def cost (s : Nat) : Nat := s / 2 ^ (M.wb + M.wb)

/-- Row `i` of a block: the entries whose row number is `i`. -/
def form (L : List Nat) (i : Nat) : Form :=
  (L.filter fun V => M.row V = i).map fun V => (M.col V, num (M.coef V) / (M.da : Rat))

def rowList (L : List Nat) : Nat → List Nat → List (Side × Form)
  | _, [] => []
  | i, s :: t => (sideOf M.ws M.ds s, M.form L i) :: rowList L (i + 1) t
def costList : Nat → List Nat → Form
  | _, [] => []
  | j, s :: t => (j, num (M.cost s) / (M.dc : Rat)) :: costList (j + 1) t
def boundList : Nat → List Nat → List (Nat × Side)
  | _, [] => []
  | j, s :: t => (j, sideOf M.wb M.db s) :: boundList (j + 1) t

/-- **The LP that the numbers mean.** Entry fields are (column, row in the block, coefficient). The rows of the blocks follow
each other. The k-th column field belongs to column k. -/
def toLP : LP where
  off := M.off
  cost := M.costList 0 (unpack M.wc M.cols)
  rows := M.rows.flatMap fun b => M.rowList (unpack M.wv b.entries) 0 (fields (M.ws + M.ws) b.sides)
  bounds := M.boundList 0 (unpack M.wc M.cols)

end Model

/-- Vector with the common denominator `den`: `2^b` signed fields of `w` bits in each chunk. -/
structure Vec where
  w : Nat
  b : Nat
  den : Nat
  tab : List Nat

/-! Programs for the kernel. The equations below them say what they compute. -/

noncomputable def fldK (w N t : Nat) : Nat :=
  Nat.mod (Nat.shiftRight N (Nat.add (nat_lit 16) (Nat.mul w t))) (Nat.pow (nat_lit 2) w)
theorem fldK_eq (w N t : Nat) : fldK w N t = fld w N t := by
  show N >>> (16 + w * t) % 2 ^ w = _
  rw [Nat.shiftRight_eq_div_pow]; rfl

noncomputable def Vec.look (v : Vec) (j : Nat) : Nat :=
  fldK v.w (nth 0 v.tab (Nat.shiftRight j v.b)) (Nat.mod j (Nat.pow (nat_lit 2) v.b))
noncomputable def Vec.val (v : Vec) (j : Nat) : Rat := num (v.look j) / (v.den : Rat)

theorem fld_lt (w N t : Nat) : fld w N t < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
theorem Vec.look_lt (v : Vec) (j : Nat) : v.look j < 2 ^ v.w := by unfold Vec.look; rw [fldK_eq]; exact fld_lt _ _ _

theorem cast_add (m n : Nat) : ((m + n : Nat) : Rat) = m + n := Rat.natCast_add m n
theorem cast_mul (m n : Nat) : ((m * n : Nat) : Rat) = m * n := Rat.natCast_mul m n
theorem num_zero : num 0 = 0 := by decide +kernel

theorem mag_eq (a b : Nat) : mag a b = (a / 2) * (b / 2) := by
  show (a >>> 1) * (b >>> 1) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
theorem sgn_eq (a b : Nat) : sgn a b = (a + b) % 2 := rfl
theorem sgn_lt (a b : Nat) : sgn a b < 2 := Nat.mod_lt _ (by decide)
theorem num_mul (a b : Nat) : num a * num b = if sgn a b = 0 then (mag a b : Rat) else -(mag a b : Rat) := by
  rw [mag_eq, sgn_eq, cast_mul]
  unfold num
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left (by omega)]
  · rw [ite_eq_left ha, ite_eq_right (by omega), ite_eq_right (by omega)]; grind
  · rw [ite_eq_right (by omega), ite_eq_left hb, ite_eq_right (by omega)]; grind
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; grind
theorem mag_lt {a b A B : Nat} (ha : a < 2 ^ A) (hb : b < 2 ^ B) : mag a b < 2 ^ (A + B) := by
  rw [mag_eq, Nat.pow_add]; exact Nat.mul_lt_mul'' (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb)

/-! #### Sums -/

def sumL {α : Type} (L : List α) (f : α → Rat) : Rat := L.foldr (fun V s => f V + s) 0
section
variable {α β : Type}
@[simp] theorem sumL_nil (f : α → Rat) : sumL [] f = 0 := rfl
@[simp] theorem sumL_cons (V : α) (L f) : sumL (V :: L) f = f V + sumL L f := rfl
theorem sumL_append (L K : List α) (f) : sumL (L ++ K) f = sumL L f + sumL K f := by
  induction L with
  | nil => simp only [List.nil_append, sumL_nil]; grind
  | cons V L ih => simp only [List.cons_append, sumL_cons, ih]; grind
theorem sumL_map (L : List α) (g : α → β) (f) : sumL (L.map g) f = sumL L fun V => f (g V) := by
  induction L with
  | nil => rfl
  | cons V L ih => simp only [List.map_cons, sumL_cons, ih]
theorem sumL_flatMap (L : List α) (g : α → List β) (f) : sumL (L.flatMap g) f = sumL L fun V => sumL (g V) f := by
  induction L with
  | nil => rfl
  | cons V L ih => simp only [List.flatMap_cons, sumL_append, sumL_cons, ih]
theorem sumL_congr {L : List α} {f g : α → Rat} (h : ∀ V ∈ L, f V = g V) : sumL L f = sumL L g := by
  induction L with
  | nil => rfl
  | cons V L ih => rw [sumL_cons, sumL_cons, h V (by simp), ih fun W hW => h W (by simp [hW])]
theorem sumL_le {L : List α} {f g : α → Rat} (h : ∀ V ∈ L, f V ≤ g V) : sumL L f ≤ sumL L g := by
  induction L with
  | nil => exact Rat.le_refl
  | cons V L ih =>
    rw [sumL_cons, sumL_cons]
    have := h V (by simp); have := ih fun W hW => h W (by simp [hW]); grind
theorem sumL_zero (L : List α) : sumL L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons V L ih => rw [sumL_cons, ih]; grind
theorem sumL_add (L : List α) (f g : α → Rat) : sumL L (fun V => f V + g V) = sumL L f + sumL L g := by
  induction L with
  | nil => simp only [sumL_nil]; grind
  | cons V L ih => simp only [sumL_cons, ih]; grind
theorem sumL_mul (L : List α) (c : Rat) (f) : sumL L (fun V => c * f V) = c * sumL L f := by
  induction L with
  | nil => simp only [sumL_nil]; grind
  | cons V L ih => simp only [sumL_cons, ih]; grind
theorem sumL_perm {L K : List α} (h : L.Perm K) (f) : sumL L f = sumL K f := by
  induction h with
  | nil => rfl
  | cons V _ ih => rw [sumL_cons, sumL_cons, ih]
  | swap V W L => simp only [sumL_cons]; grind
  | trans _ _ h1 h2 => rw [h1, h2]
theorem natL_cast (L : List α) (f : α → Nat) : ((natL L f : Nat) : Rat) = sumL L fun V => (f V : Rat) := by
  induction L with
  | nil => rfl
  | cons V L ih => rw [natL_cons, sumL_cons, cast_add, ih]
theorem natL_lt {L : List α} {f : α → Nat} {B C : Nat} (h : ∀ V ∈ L, f V < B) (hC : L.length * B ≤ C) (pos : 0 < C) :
    natL L f < C := by
  have : natL L f + L.length ≤ L.length * B := by
    clear hC
    induction L with
    | nil => simp
    | cons V L ih =>
      have a := h V (by simp); have b := ih fun W hW => h W (by simp [hW])
      simp only [natL_cons, List.length_cons, Nat.succ_mul]; omega
  cases L with
  | nil => exact pos
  | cons V L => simp only [List.length_cons] at *; omega

/-- The part of a sum with key `i`. -/
def part (L : List α) (key : α → Nat) (f : α → Rat) (i : Nat) : Rat := sumL L fun V => if key V = i then f V else 0
theorem part_mul (L : List α) (key f c i) : part L key (fun V => c * f V) i = c * part L key f i := by
  unfold part; rw [← sumL_mul]; exact sumL_congr fun V _ => by split <;> grind

/-- The lanes `2 r` and `2 r + 1` hold the positive and the negative products with key `r`. -/
theorem lanes_part {W : Nat} {l a b : α → Nat} {L : List α} (r : Nat) (h : natL L (fun V => mag (a V) (b V)) < 2 ^ W) :
    ((lane W (natL L fun V => mag (a V) (b V) * 2 ^ (W * (2 * l V + sgn (a V) (b V)))) (2 * r) : Nat) : Rat) -
      (lane W (natL L fun V => mag (a V) (b V) * 2 ^ (W * (2 * l V + sgn (a V) (b V)))) (2 * r + 1) : Nat) =
      part L l (fun V => num (a V) * num (b V)) r := by
  rw [lane_spec _ h, lane_spec _ h, natL_cast, natL_cast, show ∀ x y : Rat, x - y = x + (-1) * y by grind, ← sumL_mul, ← sumL_add]
  refine sumL_congr fun V _ => ?_
  have hs := sgn_lt (a V) (b V)
  show _ = if l V = r then num (a V) * num (b V) else 0
  rw [num_mul]
  by_cases e : l V = r
  · by_cases z : sgn (a V) (b V) = 0
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left e, ite_eq_left z]; show _ + _ * ((0 : Nat) : Rat) = _; grind
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left e, ite_eq_right z]; show ((0 : Nat) : Rat) + _ = _; grind
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e]; show ((0 : Nat) : Rat) + _ * ((0 : Nat) : Rat) = _; grind

/-- A signed sum from the sum of all magnitudes and the sum of the negative ones -/
theorem signed_sum (L : List α) (a b : α → Nat) :
    sumL L (fun V => num (a V) * num (b V)) =
      (natL L (fun V => mag (a V) (b V)) : Nat) - 2 * (natL L (fun V => mag (a V) (b V) * sgn (a V) (b V)) : Nat) := by
  rw [natL_cast, natL_cast, show ∀ x y : Rat, x - 2 * y = x + (-2) * y by grind, ← sumL_mul, ← sumL_add]
  refine sumL_congr fun V _ => ?_
  rw [num_mul]
  have hs := sgn_lt (a V) (b V)
  by_cases z : sgn (a V) (b V) = 0
  · rw [ite_eq_left z, z, Nat.mul_zero]; show _ = _ + _ * ((0 : Nat) : Rat); grind
  · rw [ite_eq_right z, show sgn (a V) (b V) = 1 by omega, Nat.mul_one]; grind
end

/-- `f lo + ... + f (lo + n - 1)` -/
def sumR (f : Nat → Rat) : Nat → Nat → Rat
  | _, 0 => 0
  | lo, n + 1 => f lo + sumR f (lo + 1) n
theorem sumR_add (f g : Nat → Rat) (lo n) : sumR (fun i => f i + g i) lo n = sumR f lo n + sumR g lo n := by
  induction n generalizing lo with
  | zero => simp only [sumR]; grind
  | succ n ih => simp only [sumR, ih]; grind
theorem sumR_append (f : Nat → Rat) (lo m n) : sumR f lo (m + n) = sumR f lo m + sumR f (lo + m) n := by
  induction m generalizing lo with
  | zero => simp only [sumR, Nat.zero_add, Nat.add_zero]; grind
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega]; simp only [sumR, ih, show lo + 1 + m = lo + (m + 1) by omega]; grind
theorem sumR_congr {f g : Nat → Rat} {lo n} (h : ∀ i, lo ≤ i → i < lo + n → f i = g i) : sumR f lo n = sumR g lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => simp only [sumR]; rw [h lo (by omega) (by omega), ih fun i a b => h i (by omega) (by omega)]
theorem sumR_zero (lo n) : sumR (fun _ => 0) lo n = 0 := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => simp only [sumR, ih]; grind
theorem sumR_single (k : Nat) (c : Rat) (lo n) (h1 : lo ≤ k) (h2 : k < lo + n) :
    sumR (fun i => if k = i then c else 0) lo n = c := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [sumR]
    by_cases h : k = lo
    · rw [sumR_congr (g := fun _ => 0) fun i a b => by rw [ite_eq_right (by omega)], sumR_zero, ite_eq_left h]; grind
    · rw [ite_eq_right h, ih (lo + 1) (by omega) (by omega)]; grind
/-- Grouping by a key that stays in the range changes nothing. -/
theorem sumR_group {α : Type} (L : List α) (key : α → Nat) (f : α → Rat) (lo n) (h : ∀ V ∈ L, lo ≤ key V ∧ key V < lo + n) :
    sumR (part L key f) lo n = sumL L f := by
  unfold part
  induction L with
  | nil => exact sumR_zero lo n
  | cons V L ih =>
    simp only [sumL_cons]
    rw [sumR_add, ih fun W hW => h W (by simp [hW]), sumR_single _ _ _ _ (h V (by simp)).1 (h V (by simp)).2]
theorem sumR_range (f : Nat → Rat) (j k : Nat) : sumR f j k = sumL (List.range k) fun t => f (j + t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumR_append, ih, List.range_succ, sumL_append]; simp only [sumR, sumL_cons, sumL_nil]

/-- `P i s` for the elements `s` of a list that starts at index `i`. -/
def AllFrom (P : Nat → Nat → Prop) : Nat → List Nat → Prop
  | _, [] => True
  | i, s :: t => P i s ∧ AllFrom P (i + 1) t
theorem AllFrom.imp {P Q : Nat → Nat → Prop} {i t} (h : AllFrom P i t) (f : ∀ i' s, P i' s → Q i' s) : AllFrom Q i t := by
  induction t generalizing i with
  | nil => trivial
  | cons s t ih => exact ⟨f i s h.1, ih h.2⟩
theorem allFrom_append {P : Nat → Nat → Prop} {i A B} : AllFrom P i (A ++ B) ↔ AllFrom P i A ∧ AllFrom P (i + A.length) B := by
  induction A generalizing i with
  | nil => simp [AllFrom]
  | cons s A ih => simp only [List.cons_append, AllFrom, ih, List.length_cons, and_assoc, show i + 1 + A.length = i + (A.length + 1) by omega]
theorem allFrom_fields {P : Nat → Nat → Prop} {i w N} : AllFrom P i (fields w N) ↔ ∀ t, t < cnt N → P (i + t) (fld w N t) := by
  unfold fields
  generalize cnt N = k
  induction k with
  | zero => simp [AllFrom]
  | succ k ih =>
    rw [List.range_succ, List.map_append, allFrom_append, ih]
    simp only [List.map_cons, List.map_nil, AllFrom, List.length_map, List.length_range, and_true]
    constructor
    · intro h t ht
      by_cases e : t = k
      · rw [e]; exact h.2
      · exact h.1 t (by omega)
    · intro h; exact ⟨fun t ht => h t (by omega), h k (by omega)⟩
theorem fields_length (w N) : (fields w N).length = cnt N := by simp [fields]

theorem Model.rowList_iff (M : Model) (L : List Nat) (P : Side × Form → Prop) (i t) :
    (∀ r ∈ M.rowList L i t, P r) ↔ AllFrom (fun i s => P (sideOf M.ws M.ds s, M.form L i)) i t := by
  induction t generalizing i with
  | nil => simp [Model.rowList, AllFrom]
  | cons s t ih => simp only [Model.rowList, List.mem_cons, forall_eq_or_imp, AllFrom, ih]
theorem Model.boundList_iff (M : Model) (P : Nat × Side → Prop) (j t) :
    (∀ b ∈ M.boundList j t, P b) ↔ AllFrom (fun j s => P (j, sideOf M.wb M.db s)) j t := by
  induction t generalizing j with
  | nil => simp [Model.boundList, AllFrom]
  | cons s t ih => simp only [Model.boundList, List.mem_cons, forall_eq_or_imp, AllFrom, ih]
theorem Model.ev_form (M : Model) (L : List Nat) (i : Nat) (x : Nat → Rat) :
    ev (M.form L i) x = part L M.row (fun V => num (M.coef V) / (M.da : Rat) * x (M.col V)) i := by
  unfold Model.form part
  induction L with
  | nil => rfl
  | cons V L ih =>
    by_cases h : M.row V = i
    · simp only [List.filter_cons, h, decide_true, ite_true, List.map_cons, ev, sumL_cons, ih]
    · simp only [List.filter_cons, h, decide_false, ite_false, sumL_cons, ih, Bool.false_eq_true]; grind

/-- `sum_j cost_j x_j` in numerators of the cost -/
def Model.costSum (M : Model) (x : Nat → Rat) : Nat → List Nat → Rat
  | _, [] => 0
  | j, s :: t => num (M.cost s) * x j + costSum M x (j + 1) t
theorem Model.ev_costList (M : Model) (x : Nat → Rat) (j t) : ev (M.costList j t) x = M.costSum x j t / (M.dc : Rat) := by
  induction t generalizing j with
  | nil => simp only [Model.costList, Model.costSum, ev]; grind
  | cons s t ih => simp only [Model.costList, Model.costSum, ev, ih]; grind
theorem Model.costSum_append (M : Model) (x : Nat → Rat) (j A B) :
    M.costSum x j (A ++ B) = M.costSum x j A + M.costSum x (j + A.length) B := by
  induction A generalizing j with
  | nil => simp only [List.nil_append, Model.costSum, List.length_nil, Nat.add_zero]; grind
  | cons s A ih => simp only [List.cons_append, Model.costSum, ih, List.length_cons, show j + 1 + A.length = j + (A.length + 1) by omega]; grind
theorem Model.costSum_fields (M : Model) (x : Nat → Rat) (j C) :
    M.costSum x j (fields M.wc C) = sumL (List.range (cnt C)) fun t => num (M.cost (fld M.wc C t)) * x (j + t) := by
  unfold fields
  generalize cnt C = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, M.costSum_append, ih, sumL_append]
    simp only [List.map_cons, List.map_nil, Model.costSum, List.length_map, List.length_range, sumL_cons, sumL_nil]
theorem Model.costSum_val (M : Model) (x : Vec) (j t) :
    M.costSum x.val j t = M.costSum (fun j => num (x.look j)) j t / (x.den : Rat) := by
  induction t generalizing j with
  | nil => simp only [Model.costSum]; grind
  | cons s t ih => simp only [Model.costSum, ih]; unfold Vec.val; grind

/-! ### Kernel programs for a plan or a ray

   A program never passes a computed number on inside a term. The kernel finds each number again in its cache by the index that
   asks for it, so no two terms differ only in a long number. One theorem covers a few thousand entries, and the kernel drops
   its cache after each theorem. -/

noncomputable def cntK (N : Nat) : Nat := Nat.mod N (nat_lit 65536)
theorem cntK_eq (N : Nat) : cntK N = cnt N := rfl

/-- `g` summed over a list. -/
noncomputable def sumF {α : Type} (g : α → Nat) (T : List α) : Nat := List.rec 0 (fun N _ ih => Nat.add (g N) ih) T
noncomputable def allF {α : Type} (g : α → Bool) (T : List α) : Bool := List.rec true (fun N _ ih => Bool.rec false ih (g N)) T
theorem sumF_eq {α : Type} (g : α → Nat) (T : List α) : sumF g T = natL T g := by
  induction T with
  | nil => rfl
  | cons N T ih => show g N + sumF g T = _; rw [ih]; rfl
theorem allF_spec {α : Type} {g : α → Bool} {T : List α} (h : allF g T = true) : ∀ N ∈ T, g N = true := by
  induction T with
  | nil => simp
  | cons N T ih =>
    have h : sel (g N) (allF g T) false = true := h
    obtain ⟨a, b⟩ := sel_and h
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hK
    · exact a
    · exact ih b K hK

theorem unpack_length (w T) : (unpack w T).length = natL T cnt := by
  induction T with
  | nil => rfl
  | cons N T ih => rw [unpack, List.flatMap_cons, List.length_append, fields_length, natL_cons, ← ih]; rfl
theorem natL_unpack (w T) (f : Nat → Nat) : natL (unpack w T) f = natL T fun N => natL (fields w N) f := by
  induction T with
  | nil => rfl
  | cons N T ih => rw [unpack, List.flatMap_cons, natL_append, natL_cons, ← ih]; rfl
theorem natL_fields (w N) (f : Nat → Nat) : natL (fields w N) f = sumN (fun t => f (fld w N t)) (cnt N) := by
  rw [sumN_eq, fields, natL_map]

/-- The products of the entries of a chunk with a vector, in lanes by the row number in the block. -/
noncomputable def rowChunk (M : Model) (x : Vec) (W N : Nat) : Nat :=
  sumN (fun t => (fun V => (fun a g => Nat.shiftLeft (Nat.mul (Nat.shiftRight a (nat_lit 1)) (Nat.shiftRight g (nat_lit 1)))
      (Nat.mul W (Nat.add (Nat.mul (nat_lit 2) (Nat.mod (Nat.shiftRight V M.wa) (Nat.pow (nat_lit 2) M.wi)))
        (Nat.mod (Nat.add a g) (nat_lit 2)))))
      (Nat.mod V (Nat.pow (nat_lit 2) M.wa)) (x.look (Nat.shiftRight V (Nat.add M.wa M.wi)))) (fldK M.wv N t)) (cntK N)
noncomputable def rowLanes (M : Model) (x : Vec) (W : Nat) (E : List Nat) : Nat := sumF (rowChunk M x W) E

/-- The product of an entry with the vector, as numerators. -/
noncomputable def Model.term (M : Model) (x : Vec) (V : Nat) : Rat := num (M.coef V) * num (x.look (M.col V))

theorem rowLanes_eq (M : Model) (x : Vec) (W : Nat) (E : List Nat) : rowLanes M x W E =
    natL (unpack M.wv E) fun V => mag (M.coef V) (x.look (M.col V)) *
      2 ^ (W * (2 * M.row V + sgn (M.coef V) (x.look (M.col V)))) := by
  rw [natL_unpack, rowLanes, sumF_eq]
  refine natL_congr fun N _ => ?_
  rw [natL_fields]
  unfold rowChunk
  congr 1
  funext t
  rw [fldK_eq]
  generalize fld M.wv N t = V
  show mag (V % 2 ^ M.wa) (x.look (V >>> (M.wa + M.wi))) <<< (W * (2 * (V >>> M.wa % 2 ^ M.wi) + sgn (V % 2 ^ M.wa) (x.look (V >>> (M.wa + M.wi))))) = _
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; rfl

theorem Model.coef_lt (M : Model) (V : Nat) : M.coef V < 2 ^ M.wa := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem Model.row_lt (M : Model) (V : Nat) : M.row V < 2 ^ M.wi := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- `close s p q` tests row side `s` against the activity `p - q`. -/
noncomputable def rowPlan (M : Model) (x : Vec) (W : Nat) (close : Nat → Nat → Nat → Bool) (b : RowBlock) : Bool :=
  sel (Nat.ble (Nat.mul (sumF cntK b.entries) (Nat.pow (nat_lit 2) (Nat.add M.wa x.w))) (Nat.pow (nat_lit 2) W))
    (allN (fun r => close (fldK (Nat.add M.ws M.ws) b.sides r) (lane W (rowLanes M x W b.entries) (Nat.mul (nat_lit 2) r))
      (lane W (rowLanes M x W b.entries) (Nat.succ (Nat.mul (nat_lit 2) r)))) (cntK b.sides)) false

theorem rowPlan_spec {M : Model} {x : Vec} {W close} {R : Nat → Rat → Prop} {b : RowBlock}
    (hc : ∀ s (p q : Nat), close s p q = true → R s ((p : Rat) - q)) (h : rowPlan M x W close b = true) :
    AllFrom (fun r s => R s (part (unpack M.wv b.entries) M.row (M.term x) r)) 0 (fields (M.ws + M.ws) b.sides) := by
  obtain ⟨h1, h2⟩ := sel_and h
  have h1 : sumF cntK b.entries * 2 ^ (M.wa + x.w) ≤ 2 ^ W := Nat.le_of_ble_eq_true h1
  rw [sumF_eq] at h1
  have hb : natL (unpack M.wv b.entries) (fun V => mag (M.coef V) (x.look (M.col V))) < 2 ^ W :=
    natL_lt (fun V _ => mag_lt (M.coef_lt V) (x.look_lt _)) (by rw [unpack_length]; exact h1) (Nat.two_pow_pos _)
  refine allFrom_fields.mpr fun r hr => ?_
  have := hc _ _ _ (allN_spec h2 r hr)
  rw [fldK_eq, rowLanes_eq] at this
  rw [Nat.zero_add]
  have e := lanes_part (l := M.row) (a := M.coef) (b := fun V => x.look (M.col V)) r hb
  show R _ (part _ _ (fun V => num (M.coef V) * num (x.look (M.col V))) r)
  rw [← e]
  exact this

/-! #### Tests of one side -/

/-- Passes the positive and the negative part of `num f`. -/
noncomputable def signed (f : Nat) (k : Nat → Nat → Bool) : Bool :=
  sel (Nat.beq (Nat.mod f (nat_lit 2)) (nat_lit 0)) (k (Nat.shiftRight f (nat_lit 1)) (nat_lit 0)) (k (nat_lit 0) (Nat.shiftRight f (nat_lit 1)))
theorem signed_spec {f : Nat} {k} (h : signed f k = true) : ∃ a b : Nat, (a : Rat) - b = num f ∧ k a b = true := by
  unfold signed at h
  have e : Nat.shiftRight f 1 = f / 2 := Nat.shiftRight_eq_div_pow f 1
  have z : ((0 : Nat) : Rat) = 0 := rfl
  unfold num
  cases hb : Nat.beq (Nat.mod f 2) 0 <;> rw [hb] at h
  · have : ¬f % 2 = 0 := fun a => by
      have : Nat.beq (f % 2) 0 = true := by rw [a]; rfl
      exact absurd (hb.symm.trans this) (by decide)
    rw [ite_eq_right this, ← e]
    exact ⟨_, _, by rw [z]; grind, h⟩
  · have : f % 2 = 0 := Nat.eq_of_beq_eq_true hb
    rw [ite_eq_left this, ← e]
    exact ⟨_, _, by rw [z]; grind, h⟩

/-- `side * kz <= (p - q) * kp + ke` for a lower side field `s`. -/
noncomputable def loOk (kp kz ke s p q : Nat) : Bool :=
  sel (Nat.beq (Nat.mod s (nat_lit 2)) (nat_lit 0)) true (signed (Nat.shiftRight s (nat_lit 1)) fun a b =>
    Nat.ble (Nat.add (Nat.mul a kz) (Nat.mul q kp)) (Nat.add (Nat.add (Nat.mul p kp) (Nat.mul b kz)) ke))
/-- `(p - q) * kp <= side * kz + ke` for an upper side field `s`. -/
noncomputable def hiOk (kp kz ke s p q : Nat) : Bool :=
  sel (Nat.beq (Nat.mod s (nat_lit 2)) (nat_lit 0)) true (signed (Nat.shiftRight s (nat_lit 1)) fun a b =>
    Nat.ble (Nat.add (Nat.mul p kp) (Nat.mul b kz)) (Nat.add (Nat.add (Nat.mul a kz) (Nat.mul q kp)) ke))
noncomputable def loF (w s : Nat) : Nat := Nat.mod s (Nat.pow (nat_lit 2) w)
noncomputable def hiF (w s : Nat) : Nat := Nat.mod (Nat.shiftRight s w) (Nat.pow (nat_lit 2) w)
noncomputable def within (w kp kz ke s p q : Nat) : Bool := sel (loOk kp kz ke (loF w s) p q) (hiOk kp kz ke (hiF w s) p q) false
/-- The same test for a direction: a side that exists must not end. -/
noncomputable def cone (w s p q : Nat) : Bool :=
  sel (sel (Nat.beq (Nat.mod (loF w s) (nat_lit 2)) (nat_lit 0)) true (Nat.ble q p))
    (sel (Nat.beq (Nat.mod (hiF w s) (nat_lit 2)) (nat_lit 0)) true (Nat.ble p q)) false

theorem loF_eq (w s) : loF w s = low w s := rfl
theorem hiF_eq (w s) : hiF w s = low w (s / 2 ^ w) := by show s >>> w % 2 ^ w = _; rw [Nat.shiftRight_eq_div_pow]; rfl
theorem cast_ble {m n : Nat} (h : Nat.ble m n = true) : (m : Rat) ≤ n := Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)

/-- What `within` tests, for the activity `v`. -/
def WithinNum (w kp kz ke s : Nat) (v : Rat) : Prop :=
  (∀ l, opt (low w s) = some l → l * kz ≤ v * kp + ke) ∧ ∀ u, opt (low w (s / 2 ^ w)) = some u → v * kp ≤ u * kz + ke
/-- What `cone` tests. -/
def ConeNum (w s : Nat) (v : Rat) : Prop :=
  (opt (low w s) ≠ none → 0 ≤ v) ∧ (opt (low w (s / 2 ^ w)) ≠ none → v ≤ 0)

theorem opt_cases {f : Nat} {l : Rat} (h : opt f = some l) : Nat.beq (Nat.mod f 2) 0 = false ∧ num (Nat.shiftRight f 1) = l := by
  unfold opt at h
  by_cases e : f % 2 = 0
  · rw [ite_eq_left e] at h; cases h
  · rw [ite_eq_right e] at h
    refine ⟨?_, by rw [show Nat.shiftRight f 1 = f / 2 from Nat.shiftRight_eq_div_pow f 1]; exact Option.some.inj h⟩
    show Nat.beq (f % 2) 0 = false
    cases hb : Nat.beq (f % 2) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) e

theorem within_spec {w kp kz ke s p q : Nat} (h : within w kp kz ke s p q = true) : WithinNum w kp kz ke s ((p : Rat) - q) := by
  obtain ⟨h1, h2⟩ := sel_and h
  rw [loF_eq] at h1; rw [hiF_eq] at h2
  constructor
  · intro l hl
    obtain ⟨e, n⟩ := opt_cases hl
    unfold loOk at h1
    rw [e, sel_false] at h1
    obtain ⟨a, b, e, hk⟩ := signed_spec h1
    have : ((a * kz + q * kp : Nat) : Rat) ≤ (p * kp + b * kz + ke : Nat) := cast_ble hk
    simp only [cast_add, cast_mul] at this
    rw [← n, ← e]; grind
  · intro l hl
    obtain ⟨e, n⟩ := opt_cases hl
    unfold hiOk at h2
    rw [e, sel_false] at h2
    obtain ⟨a, b, e, hk⟩ := signed_spec h2
    have : ((p * kp + b * kz : Nat) : Rat) ≤ (a * kz + q * kp + ke : Nat) := cast_ble hk
    simp only [cast_add, cast_mul] at this
    rw [← n, ← e]; grind

theorem cone_spec {w s p q : Nat} (h : cone w s p q = true) : ConeNum w s ((p : Rat) - q) := by
  obtain ⟨h1, h2⟩ := sel_and h
  rw [loF_eq] at h1; rw [hiF_eq] at h2
  constructor
  · intro hn
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hn
    rw [(opt_cases hl).1] at h1
    have := cast_ble (show Nat.ble q p = true from h1); grind
  · intro hn
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hn
    rw [(opt_cases hl).1] at h2
    have := cast_ble (show Nat.ble p q = true from h2); grind

/-! #### Columns -/

/-- `g j N` summed over a list of chunks. `j` is the index of the first field of the chunk. -/
noncomputable def sumC {α : Type} (n : α → Nat) (g : Nat → α → Nat) (T : List α) : Nat → Nat :=
  List.rec (fun _ => (nat_lit 0)) (fun N _ ih j => Nat.add (g j N) (ih (Nat.add j (n N)))) T
noncomputable def allC {α : Type} (n : α → Nat) (g : Nat → α → Bool) (T : List α) : Nat → Bool :=
  List.rec (fun _ => true) (fun N _ ih j => Bool.rec false (ih (Nat.add j (n N))) (g j N)) T

noncomputable def colBounds (M : Model) (x : Vec) (close : Nat → Nat → Nat → Bool) (j C : Nat) : Bool :=
  allN (fun t => signed (x.look (Nat.add j t)) (close (fldK M.wc C t))) (cntK C)
noncomputable def costOf (M : Model) (C t : Nat) : Nat := Nat.shiftRight (fldK M.wc C t) (Nat.add M.wb M.wb)
noncomputable def costAll (M : Model) (x : Vec) (j C : Nat) : Nat :=
  sumN (fun t => mag (costOf M C t) (x.look (Nat.add j t))) (cntK C)
noncomputable def costNeg (M : Model) (x : Vec) (j C : Nat) : Nat :=
  sumN (fun t => Nat.mul (mag (costOf M C t) (x.look (Nat.add j t))) (sgn (costOf M C t) (x.look (Nat.add j t)))) (cntK C)

/-- `S - 2 Q = num z` -/
noncomputable def isNum (z S Q : Nat) : Bool := signed z fun a b => Nat.beq (Nat.add S b) (Nat.add (Nat.mul (nat_lit 2) Q) a)
theorem isNum_spec {z S Q : Nat} (h : isNum z S Q = true) : (S : Rat) - 2 * Q = num z := by
  obtain ⟨a, b, e, hk⟩ := signed_spec h
  have : ((S + b : Nat) : Rat) = (2 * Q + a : Nat) := congrArg _ (Nat.eq_of_beq_eq_true hk)
  simp only [cast_add, cast_mul] at this
  have two : ((2 : Nat) : Rat) = 2 := rfl
  rw [two] at this
  grind

/-- Some consecutive columns from column `j` on: bounds, and cost `num z`. -/
noncomputable def colsPlan (M : Model) (x : Vec) (close : Nat → Nat → Nat → Bool) (T : List Nat) (j z : Nat) : Bool :=
  sel (allC cntK (colBounds M x close) T j) (isNum z (sumC cntK (costAll M x) T j) (sumC cntK (costNeg M x) T j)) false

theorem costOf_eq (M : Model) (C t : Nat) : costOf M C t = M.cost (fld M.wc C t) := by
  show Nat.shiftRight _ _ = _; rw [fldK_eq]; exact Nat.shiftRight_eq_div_pow _ _

theorem colsPlan_spec {M : Model} {x : Vec} {close} {R : Nat → Rat → Prop} {T : List Nat} {j z : Nat}
    (hc : ∀ s (p q : Nat), close s p q = true → R s ((p : Rat) - q)) (h : colsPlan M x close T j z = true) :
    AllFrom (fun j s => R s (num (x.look j))) j (unpack M.wc T) ∧ M.costSum (fun j => num (x.look j)) j (unpack M.wc T) = num z := by
  obtain ⟨h1, h2⟩ := sel_and h
  have h3 := isNum_spec h2
  constructor
  · clear h h2 h3
    induction T generalizing j with
    | nil => trivial
    | cons C T ih =>
      have h1 : sel (colBounds M x close j C) (allC cntK (colBounds M x close) T (j + cntK C)) false = true := h1
      obtain ⟨a, b⟩ := sel_and h1
      rw [unpack, List.flatMap_cons, allFrom_append, fields_length]
      refine ⟨allFrom_fields.mpr fun t ht => ?_, ih b⟩
      obtain ⟨p, q, e, hk⟩ := signed_spec (allN_spec a t ht)
      have := hc _ _ _ hk
      rw [fldK_eq, e] at this
      exact this
  · rw [← h3]
    clear h h1 h2 h3
    induction T generalizing j with
    | nil => show (0 : Rat) = ((0 : Nat) : Rat) - 2 * ((0 : Nat) : Rat); decide +kernel
    | cons C T ih =>
      show M.costSum _ j (unpack M.wc (C :: T)) = ((costAll M x j C + sumC cntK (costAll M x) T (j + cnt C) : Nat) : Rat) - 2 * (costNeg M x j C + sumC cntK (costNeg M x) T (j + cnt C) : Nat)
      rw [unpack, List.flatMap_cons, M.costSum_append, fields_length]
      have := ih (j := j + cnt C)
      rw [unpack] at this
      rw [this, M.costSum_fields]
      have e := signed_sum (List.range (cnt C)) (fun t => M.cost (fld M.wc C t)) (fun t => x.look (j + t))
      rw [e]
      have c1 : costAll M x j C = natL (List.range (cnt C)) fun t => mag (M.cost (fld M.wc C t)) (x.look (j + t)) := by
        unfold costAll; rw [sumN_eq]; exact natL_congr fun t _ => by rw [costOf_eq]; rfl
      have c2 : costNeg M x j C = natL (List.range (cnt C)) fun t => mag (M.cost (fld M.wc C t)) (x.look (j + t)) * sgn (M.cost (fld M.wc C t)) (x.look (j + t)) := by
        unfold costNeg; rw [sumN_eq]; exact natL_congr fun t _ => by rw [costOf_eq]; rfl
      rw [c1, c2, cast_add, cast_add]; grind

/-! ### Kernel programs for prices -/

/-- Pairs of two lists. `d` stands for the elements that the second list lacks. -/
noncomputable def zipD {α β : Type} (d : β) (B : List α) : List β → List (α × β) :=
  List.rec (fun _ => []) (fun b _ ih Y => (b, List.rec d (fun y _ _ => y) Y) :: ih (List.rec [] (fun _ t _ => t) Y)) B
theorem zipD_fst {α β : Type} (d : β) (B : List α) (Y) : (zipD d B Y).map Prod.fst = B := by
  induction B generalizing Y with
  | nil => rfl
  | cons b B ih => exact congrArg (b :: ·) (ih _)

/-- The side that the sign of `g` selects: the lower one for a positive number. -/
noncomputable def chosen (w s g : Nat) : Nat :=
  Nat.mod (Nat.shiftRight s (Nat.mul w (Nat.mod g (nat_lit 2)))) (Nat.pow (nat_lit 2) w)
/-- Not 0 if the selected side is infinite and `g` is not 0. -/
noncomputable def missing (o g : Nat) : Nat := Nat.mul (Nat.shiftRight g (nat_lit 1)) (Nat.sub (nat_lit 1) (Nat.mod o (nat_lit 2)))

/-- `num g` times the selected side is a lower bound for `num g * v`. -/
theorem chosen_spec {w s g : Nat} {d e v : Rat} (h : (⟨(opt (low w s)).map (· / d), (opt (low w (s / 2 ^ w))).map (· / d)⟩ : Side).Within e v)
    (hm : missing (chosen w s g) g = 0) :
    num g * num (Nat.shiftRight (chosen w s g) 1) / d - e * (Nat.shiftRight g 1 : Nat) ≤ num g * v := by
  have gm : Nat.shiftRight g 1 = g / 2 := Nat.shiftRight_eq_div_pow g 1
  have hm : g / 2 * (1 - chosen w s g % 2) = 0 := by rw [← gm]; exact hm
  have mg : (0 : Rat) ≤ (g / 2 : Nat) := Rat.natCast_nonneg
  rw [gm]
  by_cases z : g / 2 = 0
  · have n : num g = 0 := by
      unfold num; rw [z]; split <;> decide +kernel
    rw [n, z]; show _ - _ * ((0 : Nat) : Rat) ≤ _; grind
  have bit : ¬chosen w s g % 2 = 0 := fun a => by
    rw [a] at hm; exact z (by simpa using hm)
  have on : opt (chosen w s g) = some (num (Nat.shiftRight (chosen w s g) 1)) := by
    unfold opt; rw [ite_eq_right bit, show Nat.shiftRight (chosen w s g) 1 = chosen w s g / 2 from Nat.shiftRight_eq_div_pow _ 1]
  generalize num (Nat.shiftRight (chosen w s g) 1) = b at *
  rcases Nat.mod_two_eq_zero_or_one g with p | p
  · have c : chosen w s g = low w s := by
      show s >>> (w * (g % 2)) % 2 ^ w = _; rw [p]; rfl
    rw [c] at on
    have a := h.1 (b / d) (by show (opt (low w s)).map (· / d) = _; rw [on]; rfl)
    have n : num g = (g / 2 : Nat) := by unfold num; rw [ite_eq_left p]
    rw [n]
    have := Rat.mul_le_mul_of_nonneg_left a mg
    grind
  · have c : chosen w s g = low w (s / 2 ^ w) := by
      show s >>> (w * (g % 2)) % 2 ^ w = _; rw [p, Nat.mul_one, Nat.shiftRight_eq_div_pow]; rfl
    rw [c] at on
    have a := h.2 (b / d) (by show (opt (low w (s / 2 ^ w))).map (· / d) = _; rw [on]; rfl)
    have n : num g = -(g / 2 : Nat) := by unfold num; rw [ite_eq_right (by omega)]
    rw [n]
    have := Rat.mul_le_mul_of_nonneg_left a mg
    grind

/-- For numbers `g t` and pairs of sides `s t`: the sum of the magnitudes of `g t` times the chosen side, the negative part of it, and
a number that is 0 only if no chosen side is missing. -/
noncomputable def payAll (w : Nat) (s g : Nat → Nat) (k : Nat) : Nat :=
  sumN (fun t => mag (g t) (Nat.shiftRight (chosen w (s t) (g t)) (nat_lit 1))) k
noncomputable def payNeg (w : Nat) (s g : Nat → Nat) (k : Nat) : Nat :=
  sumN (fun t => Nat.mul (mag (g t) (Nat.shiftRight (chosen w (s t) (g t)) (nat_lit 1)))
    (sgn (g t) (Nat.shiftRight (chosen w (s t) (g t)) (nat_lit 1)))) k
noncomputable def payBad (w : Nat) (s g : Nat → Nat) (k : Nat) : Nat := sumN (fun t => missing (chosen w (s t) (g t)) (g t)) k
noncomputable def normOf (g : Nat → Nat) (k : Nat) : Nat := sumN (fun t => Nat.shiftRight (g t) (nat_lit 1)) k

theorem natL_zero {α : Type} {L : List α} {f : α → Nat} (h : natL L f = 0) : ∀ V ∈ L, f V = 0 := by
  induction L with
  | nil => simp
  | cons V L ih =>
    rw [natL_cons] at h
    intro W hW
    rcases List.mem_cons.mp hW with rfl | hW
    · omega
    · exact ih (by omega) W hW

theorem pay_spec {w k : Nat} {s g : Nat → Nat} {d e : Rat} {v : Nat → Rat} (h1 : payBad w s g k = 0)
    (hx : ∀ t, t < k → (⟨(opt (low w (s t))).map (· / d), (opt (low w (s t / 2 ^ w))).map (· / d)⟩ : Side).Within e (v t)) :
    ((payAll w s g k : Nat) - 2 * (payNeg w s g k : Nat)) / d - e * (normOf g k : Nat) ≤ sumL (List.range k) fun t => num (g t) * v t := by
  have c1 : payAll w s g k = natL (List.range k) fun t => mag (g t) (Nat.shiftRight (chosen w (s t) (g t)) 1) := sumN_eq _ _
  have c2 : payNeg w s g k = natL (List.range k) fun t => mag (g t) (Nat.shiftRight (chosen w (s t) (g t)) 1) * sgn (g t) (Nat.shiftRight (chosen w (s t) (g t)) 1) := sumN_eq _ _
  have c3 : normOf g k = natL (List.range k) fun t => Nat.shiftRight (g t) 1 := sumN_eq _ _
  have c4 : payBad w s g k = natL (List.range k) fun t => missing (chosen w (s t) (g t)) (g t) := sumN_eq _ _
  rw [c1, c2, c3, ← signed_sum, natL_cast]
  have : ∀ S N : Rat, S / d - e * N = 1 / d * S + -e * N := fun S N => by grind
  rw [this, ← sumL_mul, ← sumL_mul, ← sumL_add]
  refine sumL_le fun t ht => ?_
  rw [c4] at h1
  have := chosen_spec (hx t (List.mem_range.mp ht)) (natL_zero h1 t ht)
  grind

noncomputable def rowAll (M : Model) (wy : Nat) (p : RowBlock × Nat) : Nat :=
  payAll M.ws (fldK (Nat.add M.ws M.ws) p.1.sides) (fldK wy p.2) (cntK p.1.sides)
noncomputable def rowNeg (M : Model) (wy : Nat) (p : RowBlock × Nat) : Nat :=
  payNeg M.ws (fldK (Nat.add M.ws M.ws) p.1.sides) (fldK wy p.2) (cntK p.1.sides)
noncomputable def rowBad (M : Model) (wy : Nat) (p : RowBlock × Nat) : Nat :=
  payBad M.ws (fldK (Nat.add M.ws M.ws) p.1.sides) (fldK wy p.2) (cntK p.1.sides)
noncomputable def rowNorm (wy : Nat) (p : RowBlock × Nat) : Nat := normOf (fldK wy p.2) (cntK p.1.sides)

/-- Some blocks of rows: price times side is `num z`, the prices sum to `n`, and no price stands beyond the last row. -/
noncomputable def rowsDual (M : Model) (wy : Nat) (P : List (RowBlock × Nat)) (z n : Nat) : Bool :=
  sel (allF (fun p => sel (Nat.beq (rowBad M wy p) (nat_lit 0))
      (Nat.blt p.2 (Nat.pow (nat_lit 2) (Nat.add (nat_lit 16) (Nat.mul wy (cntK p.1.sides))))) false) P)
    (sel (isNum z (sumF (rowAll M wy) P) (sumF (rowNeg M wy) P)) (Nat.beq (sumF (rowNorm wy) P) n) false) false

/-- An entry times the price of its row, as numerators. -/
noncomputable def Model.priced (M : Model) (wy Y V : Nat) : Rat := num (M.coef V) * num (fld wy Y (M.row V))
/-- The priced rows of a block at `x`, times the denominator of the coefficients. -/
noncomputable def Model.paid (M : Model) (wy : Nat) (x : Nat → Rat) (p : RowBlock × Nat) : Rat :=
  sumL (unpack M.wv p.1.entries) fun V => M.priced wy p.2 V * x (M.col V)

theorem rowDual_block {M : Model} (hda : (0 : Rat) < M.da) {wy : Nat} {p : RowBlock × Nat} (h1 : rowBad M wy p = 0)
    (h2 : p.2 < 2 ^ (16 + wy * cnt p.1.sides)) {x : Nat → Rat} {e : Rat}
    (hx : AllFrom (fun i s => (sideOf M.ws M.ds s).Within e (ev (M.form (unpack M.wv p.1.entries) i) x)) 0 (fields (M.ws + M.ws) p.1.sides)) :
    (M.da : Rat) * (((rowAll M wy p : Nat) - 2 * (rowNeg M wy p : Nat)) / M.ds - e * (rowNorm wy p : Nat)) ≤ M.paid wy x p := by
  obtain ⟨b, Y⟩ := p
  have h2 : Y < 2 ^ (16 + wy * cnt b.sides) := h2
  have hx := allFrom_fields.mp hx
  simp only [Nat.zero_add] at hx
  have low : ((rowAll M wy (b, Y) : Nat) - 2 * (rowNeg M wy (b, Y) : Nat)) / (M.ds : Rat) - e * (rowNorm wy (b, Y) : Nat) ≤
      sumL (List.range (cnt b.sides)) fun r => num (fld wy Y r) * ev (M.form (unpack M.wv b.entries) r) x := by
    have g := pay_spec (v := fun r => ev (M.form (unpack M.wv b.entries) r) x) (d := M.ds) (e := e) h1 (fun r hr => by
      rw [fldK_eq]; exact hx r hr)
    have : sumL (List.range (cnt b.sides)) (fun r => num (fldK wy Y r) * ev (M.form (unpack M.wv b.entries) r) x) =
        sumL (List.range (cnt b.sides)) (fun r => num (fld wy Y r) * ev (M.form (unpack M.wv b.entries) r) x) :=
      sumL_congr fun r _ => by rw [fldK_eq]
    rw [← this]; exact g
  have eq : sumL (List.range (cnt b.sides)) (fun r => num (fld wy Y r) * ev (M.form (unpack M.wv b.entries) r) x) =
      1 / (M.da : Rat) * M.paid wy x (b, Y) := by
    have ext := sumR_append (fun r => num (fld wy Y r) * ev (M.form (unpack M.wv b.entries) r) x) 0 (cnt b.sides) (2 ^ M.wi)
    have zero : sumR (fun r => num (fld wy Y r) * ev (M.form (unpack M.wv b.entries) r) x) (0 + cnt b.sides) (2 ^ M.wi) = 0 := by
      rw [sumR_congr (g := fun _ => 0) fun i a _ => ?_, sumR_zero]
      have : fld wy Y i = 0 := by
        unfold fld
        rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by
          have := Nat.mul_le_mul_left wy (show cnt b.sides ≤ i by omega); omega))), Nat.zero_mod]
      rw [this, num_zero]; grind
    rw [zero] at ext
    have : sumL (List.range (cnt b.sides)) (fun r => num (fld wy Y r) * ev (M.form (unpack M.wv b.entries) r) x) =
      sumR (fun r => num (fld wy Y r) * ev (M.form (unpack M.wv b.entries) r) x) 0 (cnt b.sides + 2 ^ M.wi) := by
      rw [ext, sumR_range]; simp only [Nat.zero_add]; grind
    rw [this]
    unfold Model.paid
    rw [← sumL_mul, ← sumR_group _ M.row _ 0 (cnt b.sides + 2 ^ M.wi) fun V _ => ⟨Nat.zero_le _, by have := M.row_lt V; omega⟩]
    refine sumR_congr fun i _ _ => ?_
    rw [Model.ev_form]
    unfold part
    rw [← sumL_mul]
    refine sumL_congr fun V _ => ?_
    split
    · rename_i hi; unfold Model.priced; rw [← hi]; grind
    · grind
  rw [eq] at low
  have := Rat.mul_le_mul_of_nonneg_left low (Rat.le_of_lt hda)
  have c : ∀ S : Rat, (M.da : Rat) * (1 / (M.da : Rat) * S) = S := fun S => by grind
  rwa [c] at this

theorem rowsDual_spec {M : Model} (hda : (0 : Rat) < M.da) {wy z n : Nat} {P : List (RowBlock × Nat)} (h : rowsDual M wy P z n = true)
    {x : Nat → Rat} {e : Rat} (hx : ∀ p ∈ P, AllFrom (fun i s => (sideOf M.ws M.ds s).Within e
      (ev (M.form (unpack M.wv p.1.entries) i) x)) 0 (fields (M.ws + M.ws) p.1.sides)) :
    (M.da : Rat) * (num z / M.ds - e * n) ≤ sumL P (M.paid wy x) := by
  obtain ⟨h1, h2⟩ := sel_and h
  obtain ⟨h2, h3⟩ := sel_and h2
  have h2 := isNum_spec h2
  have h3 : (n : Rat) = ((sumF (rowNorm wy) P : Nat) : Rat) := congrArg _ (Nat.eq_of_beq_eq_true h3).symm
  have h1 := allF_spec h1
  rw [← h2, h3, sumF_eq, sumF_eq, sumF_eq, natL_cast, natL_cast, natL_cast]
  have : ∀ A B C : Rat, (M.da : Rat) * ((A - 2 * B) / M.ds - e * C) = M.da / M.ds * A + (-2 * M.da / M.ds * B + -e * M.da * C) := fun A B C => by grind
  rw [this, ← sumL_mul, ← sumL_mul, ← sumL_mul, ← sumL_add, ← sumL_add]
  refine sumL_le fun p hp => ?_
  obtain ⟨a, b⟩ := sel_and (h1 p hp)
  have := rowDual_block hda (Nat.eq_of_beq_eq_true a) (Nat.le_of_ble_eq_true b) (hx p hp)
  grind

/-! #### The table of chunks, and the places of the entries -/

/-- Every chunk of entries with the prices of its rows. -/
def chunkTable (P : List (RowBlock × Nat)) : List (Nat × Nat) := P.flatMap fun p => p.1.entries.map fun N => (N, p.2)
/-- Equal tables, and no chunk holds more than `2^s` entries. -/
noncomputable def tableOk (s : Nat) (A : List (Nat × Nat)) : List (Nat × Nat) → Bool :=
  List.rec (fun B => List.rec true (fun _ _ _ => false) B)
    (fun a _ ih B => List.rec false (fun b B' _ => sel (Nat.beq a.1 b.1) (sel (Nat.beq a.2 b.2)
      (sel (Nat.ble (cntK b.1) (Nat.pow (nat_lit 2) s)) (ih B') false) false) false) B) A
theorem tableOk_spec {s A} : ∀ {B}, tableOk s A B = true → A = B ∧ ∀ b ∈ B, cnt b.1 ≤ 2 ^ s := by
  induction A with
  | nil =>
    intro B h
    cases B with
    | nil => exact ⟨rfl, by simp⟩
    | cons b B => exact absurd (show false = true from h) (by decide)
  | cons a A ih =>
    intro B h
    cases B with
    | nil => exact absurd (show false = true from h) (by decide)
    | cons b B =>
      obtain ⟨h1, h⟩ := sel_and (show sel (Nat.beq a.1 b.1) _ false = true from h)
      obtain ⟨h2, h⟩ := sel_and h
      obtain ⟨h3, h⟩ := sel_and h
      obtain ⟨e, r⟩ := ih h
      refine ⟨by rw [e, Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)], ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.le_of_ble_eq_true h3
      · exact r c hc

/-- The place `c * 2^s + t` stands for entry `t` of chunk `c`. -/
def places (s : Nat) : Nat → List (Nat × Nat) → List Nat
  | _, [] => []
  | c, e :: T => ((List.range (cnt e.1)).map fun t => c * 2 ^ s + t) ++ places s (c + 1) T

/-- The entry at a place. -/
def entryAt (M : Model) (s : Nat) (T : List (Nat × Nat)) (p : Nat) : Nat := fld M.wv (T.getD (p / 2 ^ s) (0, 0)).1 (p % 2 ^ s)
/-- The numerator of the price of its row. -/
def priceAt (M : Model) (s wy : Nat) (T : List (Nat × Nat)) (p : Nat) : Nat :=
  fld wy (T.getD (p / 2 ^ s) (0, 0)).2 (M.row (entryAt M s T p))

theorem places_length (s c T) : (places s c T).length = natL T fun e => cnt e.1 := by
  induction T generalizing c with
  | nil => rfl
  | cons e T ih => simp only [places, List.length_append, List.length_map, List.length_range, ih, natL_cons]
theorem mem_places {s : Nat} {T : List (Nat × Nat)} : ∀ {c p : Nat}, c ≤ p / 2 ^ s → p % 2 ^ s < cnt (T.getD (p / 2 ^ s - c) (0, 0)).1 →
    p ∈ places s c T := by
  induction T with
  | nil => intro c p _ h; exact absurd h (by simp [cnt])
  | cons e T ih =>
    intro c p hc h
    simp only [places, List.mem_append, List.mem_map, List.mem_range]
    by_cases z : p / 2 ^ s = c
    · left
      rw [z, Nat.sub_self] at h
      exact ⟨p % 2 ^ s, h, by rw [← z, Nat.mul_comm]; exact Nat.div_add_mod _ _⟩
    · right
      refine ih (by omega) ?_
      rw [show p / 2 ^ s - c = (p / 2 ^ s - (c + 1)) + 1 by omega] at h
      simpa using h
/-- A sum over all places is a sum over all entries. -/
theorem sum_places (M : Model) (s wy : Nat) (T0 : List (Nat × Nat)) (x : Nat → Rat) (hs : ∀ b ∈ T0, cnt b.1 ≤ 2 ^ s) :
    ∀ (T : List (Nat × Nat)) (c : Nat), T0.drop c = T →
    sumL (places s c T) (fun p => num (M.coef (entryAt M s T0 p)) * num (priceAt M s wy T0 p) * x (M.col (entryAt M s T0 p))) =
      sumL T fun e => sumL (fields M.wv e.1) fun V => M.priced wy e.2 V * x (M.col V) := by
  intro T
  induction T with
  | nil => intro c _; rfl
  | cons e T ih =>
    intro c h
    have he : T0.getD c (0, 0) = e := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop, h]; rfl
    have hd : T0.drop (c + 1) = T := by rw [← List.tail_drop, h]; rfl
    have hm : e ∈ T0 := List.mem_of_mem_drop (h ▸ List.mem_cons_self)
    simp only [places, sumL_append, sumL_cons]
    rw [ih _ hd, sumL_map, fields, sumL_map]
    congr 1
    refine sumL_congr fun t ht => ?_
    have ht : t < 2 ^ s := Nat.lt_of_lt_of_le (List.mem_range.mp ht) (hs e hm)
    have d : (c * 2 ^ s + t) / 2 ^ s = c := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos s), Nat.div_eq_of_lt ht]; rfl
    have m : (c * 2 ^ s + t) % 2 ^ s = t := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    unfold priceAt entryAt Model.priced
    rw [d, m, he]

theorem perm_of_nodup {K L : List Nat} (hK : K.Nodup) (sub : ∀ V ∈ K, V ∈ L) (len : L.length ≤ K.length) : K.Perm L := by
  induction K generalizing L with
  | nil =>
    cases L with
    | nil => exact List.Perm.nil
    | cons a L => exact absurd len (by simp)
  | cons V K ih =>
    have hV := sub V (by simp)
    have hn := List.nodup_cons.mp hK
    refine List.Perm.trans (List.Perm.cons V (ih hn.2 (fun W hW => ?_) ?_)) (List.perm_cons_erase hV).symm
    · exact (List.mem_erase_of_ne (fun e => hn.1 (by subst e; exact hW))).mpr (sub W (by simp [hW]))
    · rw [List.length_erase_of_mem hV]; simp only [List.length_cons] at len; omega

/-! #### Entries in column order -/

/-- The widths of a dual certificate: price field, `2^s` places for a chunk, place field, lane. -/
structure Widths where
  wy : Nat
  s : Nat
  wp : Nat
  W : Nat

noncomputable def pairK (s : Nat) (T : List (Nat × Nat)) (p : Nat) : Nat × Nat := nth (nat_lit 0, nat_lit 0) T (Nat.shiftRight p s)
noncomputable def entryK (M : Model) (s : Nat) (T : List (Nat × Nat)) (p : Nat) : Nat :=
  fldK M.wv (pairK s T p).1 (Nat.mod p (Nat.pow (nat_lit 2) s))
noncomputable def priceK (M : Model) (s wy : Nat) (T : List (Nat × Nat)) (p V : Nat) : Nat :=
  fldK wy (pairK s T p).2 (Nat.mod (Nat.shiftRight V M.wa) (Nat.pow (nat_lit 2) M.wi))
noncomputable def colK (M : Model) (V : Nat) : Nat := Nat.shiftRight V (Nat.add M.wa M.wi)

theorem pairK_eq (s T p) : pairK s T p = T.getD (p / 2 ^ s) (0, 0) := by
  unfold pairK; rw [nth_eq, show Nat.shiftRight p s = p / 2 ^ s from Nat.shiftRight_eq_div_pow _ _]
theorem entryK_eq (M s T p) : entryK M s T p = entryAt M s T p := by unfold entryK; rw [fldK_eq, pairK_eq]; rfl
theorem priceK_eq (M s wy T p) : priceK M s wy T p (entryK M s T p) = priceAt M s wy T p := by
  unfold priceK; rw [fldK_eq, pairK_eq, entryK_eq]
  show fld wy _ (Nat.shiftRight _ _ % 2 ^ M.wi) = _
  rw [show ∀ a b, Nat.shiftRight a b = a / 2 ^ b from Nat.shiftRight_eq_div_pow]; rfl
theorem colK_eq (M V) : colK M V = M.col V := Nat.shiftRight_eq_div_pow _ _

/-- The products of entries with prices, in lanes by the column. `I` holds places. -/
noncomputable def colChunk (M : Model) (w : Widths) (T : List (Nat × Nat)) (j I : Nat) : Nat :=
  sumN (fun t => (fun p => (fun V => (fun a g => Nat.shiftLeft (Nat.mul (Nat.shiftRight a (nat_lit 1)) (Nat.shiftRight g (nat_lit 1)))
      (Nat.mul w.W (Nat.add (Nat.mul (nat_lit 2) (Nat.sub (colK M V) j)) (Nat.mod (Nat.add a g) (nat_lit 2)))))
      (Nat.mod V (Nat.pow (nat_lit 2) M.wa)) (priceK M w.s w.wy T p V)) (entryK M w.s T p)) (fldK w.wp I t)) (cntK I)
/-- Column and place in one number. It increases along the column order. -/
noncomputable def keyK (M : Model) (w : Widths) (T : List (Nat × Nat)) (I t : Nat) : Nat :=
  (fun p => Nat.add (Nat.mul (colK M (entryK M w.s T p)) (Nat.pow (nat_lit 2) w.wp)) p) (fldK w.wp I t)
/-- One more than the key before number `t`. -/
noncomputable def floorK (M : Model) (w : Widths) (T : List (Nat × Nat)) (I lo t : Nat) : Nat :=
  Nat.rec lo (fun u _ => Nat.succ (keyK M w T I u)) t
/-- The places of the chunks `Q` exist, and their keys increase from `lo` to below `hi`. -/
noncomputable def ordered (M : Model) (w : Widths) (T : List (Nat × Nat)) (hi : Nat) (Q : List Nat) : Nat → Bool :=
  List.rec (fun lo => Nat.ble lo hi) (fun I _ ih lo => sel (allN (fun t =>
      Bool.rec false (Nat.ble (floorK M w T I lo t) (keyK M w T I t))
        (Nat.blt (Nat.mod (fldK w.wp I t) (Nat.pow (nat_lit 2) w.s)) (cntK (pairK w.s T (fldK w.wp I t)).1))) (cntK I))
      (ih (floorK M w T I lo (cntK I))) false) Q

def keyOf (M : Model) (w : Widths) (T : List (Nat × Nat)) (p : Nat) : Nat := M.col (entryAt M w.s T p) * 2 ^ w.wp + p
theorem keyK_eq (M w T I t) : keyK M w T I t = keyOf M w T (fld w.wp I t) := by
  unfold keyK
  rw [fldK_eq]
  show colK M (entryK M w.s T _) * 2 ^ w.wp + _ = _
  rw [colK_eq, entryK_eq]; rfl

/-- Strictly increasing keys from `lo` on, up to `hi`. -/
def Asc (key : Nat → Nat) (hi : Nat) : Nat → List Nat → Prop
  | lo, [] => lo ≤ hi
  | lo, p :: t => lo ≤ key p ∧ Asc key hi (key p + 1) t
theorem Asc.range {key hi} {t : List Nat} : ∀ {lo}, Asc key hi lo t → lo ≤ hi ∧ ∀ p ∈ t, lo ≤ key p ∧ key p < hi := by
  induction t with
  | nil => intro lo h; exact ⟨h, by simp⟩
  | cons a t ih =>
    intro lo h
    obtain ⟨b, c⟩ := ih h.2
    have := h.1
    refine ⟨by omega, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    · have := c p hp; omega
theorem Asc.nodup {key hi} {t : List Nat} : ∀ {lo}, Asc key hi lo t → t.Nodup := by
  induction t with
  | nil => intro _ _; exact List.nodup_nil
  | cons a t ih =>
    intro lo h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, ih h.2⟩
    have := (h.2.range).2 a ha; omega
theorem Asc.append {key mid hi} {B : List Nat} {A : List Nat} : ∀ {lo}, Asc key mid lo A → Asc key hi mid B → Asc key hi lo (A ++ B) := by
  induction A with
  | nil =>
    intro lo a b
    have a : lo ≤ mid := a
    cases B with
    | nil => exact Nat.le_trans a b
    | cons p t => exact ⟨Nat.le_trans a b.1, b.2⟩
  | cons p t ih => intro lo a b; exact ⟨a.1, ih a.2 b⟩

theorem ordered_spec {M w T hi} {Q : List Nat} : ∀ {lo}, ordered M w T hi Q lo = true →
    Asc (keyOf M w T) hi lo (unpack w.wp Q) ∧ ∀ p ∈ unpack w.wp Q, p % 2 ^ w.s < cnt (T.getD (p / 2 ^ w.s) (0, 0)).1 := by
  induction Q with
  | nil => intro lo h; exact ⟨Nat.le_of_ble_eq_true h, by simp [unpack]⟩
  | cons I Q ih =>
    intro lo h
    obtain ⟨h1, h2⟩ := sel_and (show sel _ (ordered M w T hi Q (floorK M w T I lo (cntK I))) false = true from h)
    obtain ⟨a, b⟩ := ih h2
    have h1 := allN_spec h1
    have key : ∀ k, k ≤ cnt I → Asc (keyOf M w T) (floorK M w T I lo k) lo ((List.range k).map (fld w.wp I)) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.le_refl _
      | succ k ihk =>
        intro hk
        rw [List.range_succ, List.map_append]
        refine (ihk (by omega)).append ⟨?_, ?_⟩
        · obtain ⟨_, c⟩ := sel_and (show sel _ _ false = true from h1 k hk)
          rw [← keyK_eq]; exact Nat.le_of_ble_eq_true c
        · show keyOf M w T _ + 1 ≤ Nat.succ (keyK M w T I k)
          rw [keyK_eq]; exact Nat.le_refl _
    rw [unpack, List.flatMap_cons]
    refine ⟨(key _ (Nat.le_refl _)).append a, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      obtain ⟨c, _⟩ := sel_and (show sel _ _ false = true from h1 t (List.mem_range.mp ht))
      have c := Nat.le_of_ble_eq_true c
      rw [fldK_eq, pairK_eq] at c
      exact c
    · exact b p hp

theorem colChunk_eq (M w T j I) : colChunk M w T j I = natL (fields w.wp I) fun p =>
    mag (M.coef (entryAt M w.s T p)) (priceAt M w.s w.wy T p) *
      2 ^ (w.W * (2 * (M.col (entryAt M w.s T p) - j) + sgn (M.coef (entryAt M w.s T p)) (priceAt M w.s w.wy T p))) := by
  rw [natL_fields]
  unfold colChunk
  congr 1
  funext t
  rw [fldK_eq]
  generalize fld w.wp I t = p
  show mag (entryK M w.s T p % 2 ^ M.wa) (priceK M w.s w.wy T p (entryK M w.s T p)) <<<
    (w.W * (2 * (colK M (entryK M w.s T p) - j) + sgn (entryK M w.s T p % 2 ^ M.wa) (priceK M w.s w.wy T p (entryK M w.s T p)))) = _
  rw [Nat.shiftLeft_eq, priceK_eq, entryK_eq, colK_eq]; rfl

/-- `p - q` as a signed number -/
noncomputable def net (p q : Nat) : Nat :=
  sel (Nat.ble q p) (Nat.mul (nat_lit 2) (Nat.sub p q)) (Nat.succ (Nat.mul (nat_lit 2) (Nat.sub q p)))
theorem net_spec (p q : Nat) : num (net p q) = (p : Rat) - q := by
  have sub : ∀ {a b : Nat}, b ≤ a → ((a - b : Nat) : Rat) = a - b := fun {a b} h => by
    have : ((a - b + b : Nat) : Rat) = a := congrArg _ (Nat.sub_add_cancel h)
    rw [cast_add] at this; grind
  unfold net
  cases h : Nat.ble q p
  · have : p ≤ q := by
      rcases Nat.le_total q p with a | a
      · rw [Nat.ble_eq_true_of_le a] at h; cases h
      · exact a
    show num (2 * (q - p) + 1) = _
    unfold num
    rw [ite_eq_right (by omega), show (2 * (q - p) + 1) / 2 = q - p by omega, sub this]; grind
  · show num (2 * (p - q)) = _
    unfold num
    rw [ite_eq_left (by omega), show 2 * (p - q) / 2 = p - q by omega, sub (Nat.le_of_ble_eq_true h)]

/-- Cost times `k2` minus the priced entries of the column. -/
noncomputable def reduced (W k2 L c t : Nat) : Nat :=
  sel (Nat.beq (Nat.mod c (nat_lit 2)) (nat_lit 0))
    (net (Nat.add (Nat.mul (Nat.shiftRight c (nat_lit 1)) k2) (lane W L (Nat.succ (Nat.mul (nat_lit 2) t)))) (lane W L (Nat.mul (nat_lit 2) t)))
    (net (lane W L (Nat.succ (Nat.mul (nat_lit 2) t))) (Nat.add (Nat.mul (Nat.shiftRight c (nat_lit 1)) k2) (lane W L (Nat.mul (nat_lit 2) t))))
theorem reduced_spec (W k2 L c t : Nat) :
    num (reduced W k2 L c t) = k2 * num c - ((lane W L (2 * t) : Nat) - (lane W L (2 * t + 1) : Nat)) := by
  have half : Nat.shiftRight c 1 = c / 2 := Nat.shiftRight_eq_div_pow c 1
  unfold reduced
  cases hb : Nat.beq (Nat.mod c 2) 0
  · have : ¬c % 2 = 0 := fun a => absurd (hb.symm.trans (show Nat.beq (c % 2) 0 = true by rw [a]; rfl)) (by decide)
    rw [sel_false, net_spec, half]
    show _ - ((c / 2 * k2 + lane W L (2 * t) : Nat) : Rat) = _
    rw [cast_add, cast_mul]; unfold num; rw [ite_eq_right this]
    show ((lane W L (2 * t + 1) : Nat) : Rat) - _ = _; grind
  · have : c % 2 = 0 := Nat.eq_of_beq_eq_true hb
    rw [sel_true, net_spec, half]
    show ((c / 2 * k2 + lane W L (2 * t + 1) : Nat) : Rat) - (lane W L (2 * t) : Nat) = _
    rw [cast_add, cast_mul]; unfold num; rw [ite_eq_left this]; grind

/-- The reduced costs of a chunk of columns. `p.2` holds the places of its entries. -/
noncomputable def colLanes (M : Model) (w : Widths) (T : List (Nat × Nat)) (j : Nat) (p : Nat × List Nat) : Nat := sumF (colChunk M w T j) p.2
noncomputable def redOf (M : Model) (w : Widths) (T : List (Nat × Nat)) (k2 j : Nat) (p : Nat × List Nat) (t : Nat) : Nat :=
  reduced w.W k2 (colLanes M w T j p) (costOf M p.1 t) t
noncomputable def colAll (M : Model) (w : Widths) (T : List (Nat × Nat)) (k2 j : Nat) (p : Nat × List Nat) : Nat :=
  payAll M.wb (fldK M.wc p.1) (redOf M w T k2 j p) (cntK p.1)
noncomputable def colNeg (M : Model) (w : Widths) (T : List (Nat × Nat)) (k2 j : Nat) (p : Nat × List Nat) : Nat :=
  payNeg M.wb (fldK M.wc p.1) (redOf M w T k2 j p) (cntK p.1)
noncomputable def colBad (M : Model) (w : Widths) (T : List (Nat × Nat)) (k2 j : Nat) (p : Nat × List Nat) : Nat :=
  payBad M.wb (fldK M.wc p.1) (redOf M w T k2 j p) (cntK p.1)
noncomputable def colDual (M : Model) (w : Widths) (T : List (Nat × Nat)) (k2 j : Nat) (p : Nat × List Nat) : Bool :=
  sel (Nat.ble (Nat.mul (sumF cntK p.2) (Nat.pow (nat_lit 2) (Nat.add M.wa w.wy))) (Nat.pow (nat_lit 2) w.W))
    (sel (ordered M w T (Nat.mul (Nat.add j (cntK p.1)) (Nat.pow (nat_lit 2) w.wp)) p.2 (Nat.mul j (Nat.pow (nat_lit 2) w.wp)))
      (Nat.beq (colBad M w T k2 j p) (nat_lit 0)) false) false

/-- The entry at a place times its price and the value of its column. -/
def placeTerm (M : Model) (w : Widths) (T : List (Nat × Nat)) (x : Nat → Rat) (p : Nat) : Rat :=
  num (M.coef (entryAt M w.s T p)) * num (priceAt M w.s w.wy T p) * x (M.col (entryAt M w.s T p))
def allPlaces (w : Widths) (P : List (Nat × List Nat)) : List Nat := P.flatMap fun p => unpack w.wp p.2

/-- What the tests of columns from `j` on show: the places are different, and the reduced costs at the column bounds sum to `z`. -/
def ColsDual (M : Model) (w : Widths) (T : List (Nat × Nat)) (k2 j : Nat) (P : List (Nat × List Nat)) (z : Rat) : Prop :=
  Asc (keyOf M w T) ((j + (unpack M.wc (P.map Prod.fst)).length) * 2 ^ w.wp) (j * 2 ^ w.wp) (allPlaces w P) ∧
  (∀ p ∈ allPlaces w P, p % 2 ^ w.s < cnt (T.getD (p / 2 ^ w.s) (0, 0)).1) ∧
  ∀ x : Nat → Rat, AllFrom (fun j s => (sideOf M.wb M.db s).Within 0 (x j)) j (unpack M.wc (P.map Prod.fst)) →
    z / M.db ≤ k2 * M.costSum x j (unpack M.wc (P.map Prod.fst)) - sumL (allPlaces w P) (placeTerm M w T x)

theorem unpack_append (w A B) : unpack w (A ++ B) = unpack w A ++ unpack w B := List.flatMap_append
theorem allPlaces_append (w A B) : allPlaces w (A ++ B) = allPlaces w A ++ allPlaces w B := List.flatMap_append

theorem ColsDual.nil (M w T k2 j) : ColsDual M w T k2 j [] 0 :=
  ⟨Nat.le_refl _, fun _ h => absurd h (by simp [allPlaces]), fun x _ => by
    show (0 : Rat) / M.db ≤ k2 * (0 : Rat) - 0; grind⟩
theorem ColsDual.append {M w T k2 j A B a b} (h1 : ColsDual M w T k2 j A a)
    (h2 : ColsDual M w T k2 (j + (unpack M.wc (A.map Prod.fst)).length) B b) : ColsDual M w T k2 j (A ++ B) (a + b) := by
  obtain ⟨p1, q1, r1⟩ := h1
  obtain ⟨p2, q2, r2⟩ := h2
  unfold ColsDual
  rw [List.map_append, unpack_append, allPlaces_append, List.length_append, ← Nat.add_assoc]
  refine ⟨p1.append p2, fun p hp => (List.mem_append.mp hp).elim (q1 p) (q2 p), fun x hx => ?_⟩
  obtain ⟨x1, x2⟩ := allFrom_append.mp hx
  have := r1 x x1
  have := r2 x x2
  rw [M.costSum_append, sumL_append]; grind

theorem colDual_spec {M w T k2 j} {p : Nat × List Nat} (h : colDual M w T k2 j p = true) :
    ColsDual M w T k2 j [p] ((colAll M w T k2 j p : Nat) - 2 * (colNeg M w T k2 j p : Nat)) := by
  obtain ⟨h1, h⟩ := sel_and h
  obtain ⟨h2, h3⟩ := sel_and h
  have h1 : sumF cntK p.2 * 2 ^ (M.wa + w.wy) ≤ 2 ^ w.W := Nat.le_of_ble_eq_true h1
  rw [sumF_eq] at h1
  have h3 := Nat.eq_of_beq_eq_true h3
  obtain ⟨asc, ok⟩ := ordered_spec h2
  obtain ⟨C, Q⟩ := p
  have pl : allPlaces w [(C, Q)] = unpack w.wp Q := by simp [allPlaces]
  have cl : unpack M.wc ([(C, Q)].map Prod.fst) = fields M.wc C := by simp [unpack]
  unfold ColsDual
  rw [pl, cl, fields_length]
  refine ⟨asc, ok, fun x hx => ?_⟩
  have hx := allFrom_fields.mp hx
  have rng : ∀ q ∈ unpack w.wp Q, j ≤ M.col (entryAt M w.s T q) ∧ M.col (entryAt M w.s T q) < j + cnt C := by
    intro q hq
    have ⟨a, b⟩ := (asc.range).2 q hq
    have small : q < 2 ^ w.wp := by
      obtain ⟨I, _, hI⟩ := List.mem_flatMap.mp hq
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hI
      exact fld_lt _ _ _
    have a : j * 2 ^ w.wp ≤ M.col (entryAt M w.s T q) * 2 ^ w.wp + q := a
    have b : M.col (entryAt M w.s T q) * 2 ^ w.wp + q < (j + cnt C) * 2 ^ w.wp := b
    constructor
    · have : j * 2 ^ w.wp < (M.col (entryAt M w.s T q) + 1) * 2 ^ w.wp := by rw [Nat.succ_mul]; omega
      have := Nat.lt_of_mul_lt_mul_right this; omega
    · have : M.col (entryAt M w.s T q) * 2 ^ w.wp < (j + cnt C) * 2 ^ w.wp := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) b
      exact Nat.lt_of_mul_lt_mul_right this
  have hb : natL (unpack w.wp Q) (fun q => mag (M.coef (entryAt M w.s T q)) (priceAt M w.s w.wy T q)) < 2 ^ w.W :=
    natL_lt (fun q _ => mag_lt (M.coef_lt _) (fld_lt _ _ _)) (by rw [unpack_length]; exact h1) (Nat.two_pow_pos _)
  have lan : colLanes M w T j (C, Q) = natL (unpack w.wp Q) fun p =>
      mag (M.coef (entryAt M w.s T p)) (priceAt M w.s w.wy T p) *
        2 ^ (w.W * (2 * (M.col (entryAt M w.s T p) - j) + sgn (M.coef (entryAt M w.s T p)) (priceAt M w.s w.wy T p))) := by
    rw [natL_unpack, colLanes, sumF_eq]; exact natL_congr fun I _ => colChunk_eq _ _ _ _ _
  have red : ∀ t, num (redOf M w T k2 j (C, Q) t) = k2 * num (M.cost (fld M.wc C t)) -
      part (unpack w.wp Q) (fun q => M.col (entryAt M w.s T q) - j)
        (fun q => num (M.coef (entryAt M w.s T q)) * num (priceAt M w.s w.wy T q)) t := by
    intro t
    unfold redOf
    rw [reduced_spec, costOf_eq, lan]
    have := lanes_part (l := fun q => M.col (entryAt M w.s T q) - j) (a := fun q => M.coef (entryAt M w.s T q))
      (b := fun q => priceAt M w.s w.wy T q) t hb
    rw [← this]
  have g := pay_spec (v := fun t => x (j + t)) (d := M.db) (e := 0) h3 (fun t ht => by rw [fldK_eq]; exact hx t ht)
  have key : sumL (List.range (cnt C)) (fun t => num (redOf M w T k2 j (C, Q) t) * x (j + t)) =
      k2 * M.costSum x j (fields M.wc C) - sumL (unpack w.wp Q) (placeTerm M w T x) := by
    rw [M.costSum_fields, show ∀ a b : Rat, a - b = a + (-1) * b by grind, ← sumL_mul]
    have s2 : sumL (unpack w.wp Q) (placeTerm M w T x) = sumL (List.range (cnt C)) fun t =>
        part (unpack w.wp Q) (fun q => M.col (entryAt M w.s T q) - j)
          (fun q => num (M.coef (entryAt M w.s T q)) * num (priceAt M w.s w.wy T q)) t * x (j + t) := by
      rw [← sumR_group _ (fun q => M.col (entryAt M w.s T q) - j) _ 0 (cnt C) (fun q hq => by have := rng q hq; omega), sumR_range]
      refine sumL_congr fun t _ => ?_
      unfold part
      rw [Nat.zero_add, show ∀ a b : Rat, a * b = b * a from fun a b => by grind, ← sumL_mul]
      refine sumL_congr fun q hq => ?_
      have := rng q hq
      split
      · rename_i e; have e : M.col (entryAt M w.s T q) - j = t := e
        unfold placeTerm; rw [show M.col (entryAt M w.s T q) = j + t by omega]; grind
      · grind
    rw [s2, ← sumL_mul, ← sumL_add]
    refine sumL_congr fun t _ => ?_
    rw [red]; grind
  rw [← key]
  have z : ∀ a b c : Rat, a / b - 0 * c = a / b := fun a b c => by grind
  rw [z] at g
  exact g

/-! #### Groups. One theorem of a certificate covers one pass over one group. -/

structure RowGroup where
  rows : List RowBlock
  prices : List Nat := []
  /-- prices times sides as a signed number, sum of the prices, number of entries -/
  side : Nat := 0
  norm : Nat := 0
  count : Nat := 0
structure ColGroup where
  /-- index of the first column -/
  first : Nat
  cols : List Nat
  order : List (List Nat) := []
  /-- cost of the plan and of the ray in these columns, reduced costs at the bounds, number of entries -/
  plan : Nat := 0
  ray : Nat := 0
  bound : Nat := 0
  count : Nat := 0

noncomputable def RowGroup.pairs (G : RowGroup) : List (RowBlock × Nat) := zipD (nat_lit 0) G.rows G.prices
noncomputable def ColGroup.pairs (G : ColGroup) : List (Nat × List Nat) := zipD [] G.cols G.order

noncomputable def RowGroup.dual (M : Model) (w : Widths) (G : RowGroup) : Bool :=
  sel (rowsDual M w.wy G.pairs G.side G.norm) (Nat.beq (sumF (fun b => sumF cntK b.entries) G.rows) G.count) false
noncomputable def ColGroup.dual (M : Model) (w : Widths) (T : List (Nat × Nat)) (k2 : Nat) (G : ColGroup) : Bool :=
  sel (allC (fun p => cntK p.1) (colDual M w T k2) G.pairs G.first)
    (sel (isNum G.bound (sumC (fun p => cntK p.1) (colAll M w T k2) G.pairs G.first) (sumC (fun p => cntK p.1) (colNeg M w T k2) G.pairs G.first))
      (Nat.beq (sumF (fun p => sumF cntK p.2) G.pairs) G.count) false) false

/-- `num z` is the sum of the signed numbers `f G`. -/
noncomputable def sumsTo {α : Type} (f : α → Nat) (L : List α) (z : Nat) : Bool :=
  isNum z (sumF (fun G => Nat.shiftRight (f G) (nat_lit 1)) L) (sumF (fun G => Nat.mul (Nat.shiftRight (f G) (nat_lit 1)) (Nat.mod (f G) (nat_lit 2))) L)
/-- Each group starts where the one before ends. -/
noncomputable def chained (L : List ColGroup) : Nat → Bool :=
  List.rec (fun _ => true) (fun G _ ih j => sel (Nat.beq G.first j) (ih (Nat.add j (sumF cntK G.cols))) false) L

theorem sumsTo_spec {α : Type} {f : α → Nat} {L : List α} {z} (h : sumsTo f L z = true) : num z = sumL L fun G => num (f G) := by
  have := isNum_spec h
  rw [← this, sumF_eq, sumF_eq, natL_cast, natL_cast, show ∀ a b : Rat, a - 2 * b = a + (-2) * b by grind, ← sumL_mul, ← sumL_add]
  refine sumL_congr fun G _ => ?_
  rw [show ∀ a b : Nat, Nat.mul a b = a * b from fun _ _ => rfl, cast_mul, show Nat.shiftRight (f G) 1 = f G / 2 from Nat.shiftRight_eq_div_pow _ 1]
  show _ + _ * (_ * ((f G % 2 : Nat) : Rat)) = _
  unfold num
  rcases Nat.mod_two_eq_zero_or_one (f G) with e | e
  · rw [ite_eq_left e, e]; show _ + _ * (_ * ((0 : Nat) : Rat)) = _; grind
  · rw [ite_eq_right (by omega), e]; show _ + _ * (_ * ((1 : Nat) : Rat)) = _; grind

theorem colsDual_spec {M w T k2 z} {P : List (Nat × List Nat)} : ∀ {j}, allC (fun p => cntK p.1) (colDual M w T k2) P j = true →
    (sumC (fun p => cntK p.1) (colAll M w T k2) P j : Nat) - 2 * (sumC (fun p => cntK p.1) (colNeg M w T k2) P j : Nat) = (z : Rat) →
    ColsDual M w T k2 j P z := by
  suffices ∀ {j}, allC (fun p => cntK p.1) (colDual M w T k2) P j = true → ColsDual M w T k2 j P
      ((sumC (fun p => cntK p.1) (colAll M w T k2) P j : Nat) - 2 * (sumC (fun p => cntK p.1) (colNeg M w T k2) P j : Nat)) by
    intro j h e; rw [← e]; exact this h
  induction P with
  | nil => intro j _; have := ColsDual.nil M w T k2 j; refine cast ?_ this; congr 1; show (0 : Rat) = ((0 : Nat) : Rat) - 2 * ((0 : Nat) : Rat); decide +kernel
  | cons p P ih =>
    intro j h
    obtain ⟨a, b⟩ := sel_and (show sel (colDual M w T k2 j p) (allC (fun p => cntK p.1) (colDual M w T k2) P (j + cnt p.1)) false = true from h)
    have c := (colDual_spec a).append (B := P) (by
      rw [show unpack M.wc ([p].map Prod.fst) = fields M.wc p.1 by simp [unpack], fields_length]; exact ih b)
    refine cast ?_ c
    show ColsDual M w T k2 j (p :: P) _ = ColsDual M w T k2 j (p :: P)
      (((colAll M w T k2 j p + sumC (fun p => cntK p.1) (colAll M w T k2) P (j + cnt p.1) : Nat) : Rat) -
        2 * (colNeg M w T k2 j p + sumC (fun p => cntK p.1) (colNeg M w T k2) P (j + cnt p.1) : Nat))
    congr 1
    rw [cast_add, cast_add]; grind

/-! ### The LP of the numbers -/

/-- All denominators are positive. -/
def Model.pos (M : Model) : Bool := Nat.blt 0 M.da && Nat.blt 0 M.dc && Nat.blt 0 M.ds && Nat.blt 0 M.db
theorem cast_pos {n : Nat} (h : Nat.blt 0 n = true) : (0 : Rat) < n := Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)
theorem Model.pos_spec {M : Model} (h : M.pos = true) : (0 : Rat) < M.da ∧ (0 : Rat) < M.dc ∧ (0 : Rat) < M.ds ∧ (0 : Rat) < M.db := by
  simp only [Model.pos, Bool.and_eq_true] at h
  exact ⟨cast_pos h.1.1.1, cast_pos h.1.1.2, cast_pos h.1.2, cast_pos h.2⟩

theorem Model.rows_iff (M : Model) (P : Side × Form → Prop) : (∀ r ∈ M.toLP.rows, P r) ↔
    ∀ b ∈ M.rows, AllFrom (fun i s => P (sideOf M.ws M.ds s, M.form (unpack M.wv b.entries) i)) 0 (fields (M.ws + M.ws) b.sides) := by
  constructor
  · intro h b hb; exact (M.rowList_iff _ P 0 _).mp fun r hr => h r (List.mem_flatMap.mpr ⟨b, hb, hr⟩)
  · intro h r hr
    obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp hr
    exact (M.rowList_iff _ P 0 _).mpr (h b hb) r hr

/-! #### Plans and rays -/

theorem scale_lo {l v s d c e : Rat} (hs : 0 < s) (hd : 0 < d) (hc : 0 < c)
    (h : l * (c * d) ≤ v * (s * d) + e * s * c) : l / s - e / d ≤ v / c := by
  apply Classical.byContradiction
  intro hn
  have a := Rat.mul_pos (show 0 < l / s - e / d - v / c by grind) (Rat.mul_pos (Rat.mul_pos hs hd) hc)
  have b : (l / s - e / d - v / c) * (s * d * c) = l * (c * d) - e * s * c - v * (s * d) := by grind
  grind
theorem scale_hi {l v s d c e : Rat} (hs : 0 < s) (hd : 0 < d) (hc : 0 < c)
    (h : v * (s * d) ≤ l * (c * d) + e * s * c) : v / c ≤ l / s + e / d := by
  apply Classical.byContradiction
  intro hn
  have a := Rat.mul_pos (show 0 < v / c - l / s - e / d by grind) (Rat.mul_pos (Rat.mul_pos hs hd) hc)
  have b : (v / c - l / s - e / d) * (s * d * c) = v * (s * d) - l * (c * d) - e * s * c := by grind
  grind

theorem Model.ev_form_val (M : Model) (x : Vec) (L i) :
    ev (M.form L i) x.val = part L M.row (M.term x) i / ((M.da : Rat) * x.den) := by
  rw [Model.ev_form]
  have : (fun V => num (M.coef V) / (M.da : Rat) * x.val (M.col V)) = fun V => 1 / ((M.da : Rat) * x.den) * M.term x V := by
    funext V; unfold Vec.val Model.term; grind
  rw [this, part_mul]; grind

/-- The tests of all groups of columns: every column passes, and the cost is `num z`. -/
theorem cols_plan {M : Model} {x : Vec} {close} {R : Nat → Rat → Prop} {C : List ColGroup} {f : ColGroup → Nat} {z : Nat}
    (hc : ∀ s (p q : Nat), close s p q = true → R s ((p : Rat) - q)) (h1 : ∀ G ∈ C, colsPlan M x close G.cols G.first (f G) = true)
    (h2 : chained C 0 = true) (h3 : sumsTo f C z = true) :
    AllFrom (fun j s => R s (num (x.look j))) 0 (unpack M.wc (C.flatMap ColGroup.cols)) ∧
      M.costSum (fun j => num (x.look j)) 0 (unpack M.wc (C.flatMap ColGroup.cols)) = num z := by
  rw [sumsTo_spec h3]
  clear h3
  generalize 0 = j at h2 ⊢
  induction C generalizing j with
  | nil => exact ⟨trivial, rfl⟩
  | cons G C ih =>
    obtain ⟨a, b⟩ := sel_and (show sel (Nat.beq G.first j) (chained C (j + sumF cntK G.cols)) false = true from h2)
    have a := Nat.eq_of_beq_eq_true a
    obtain ⟨c1, c2⟩ := colsPlan_spec hc (h1 G (by simp))
    rw [a] at c1 c2
    have ih := ih (fun K hK => h1 K (by simp [hK])) _ b
    rw [sumF_eq, show natL G.cols cntK = (unpack M.wc G.cols).length from (unpack_length _ _).symm] at ih
    rw [List.flatMap_cons, unpack_append, allFrom_append, M.costSum_append, sumL_cons, c2, ih.2]
    exact ⟨⟨c1, ih.1⟩, rfl⟩

/-- **Plan.** The tests give a plan of the LP with every row side moved outward by `en / ed`, and its exact cost. -/
theorem Model.plan {M : Model} {x : Vec} {W en ed z : Nat} {R : List RowGroup} {C : List ColGroup} (pos : M.pos = true)
    (px : Nat.blt 0 x.den = true) (pe : Nat.blt 0 ed = true) (hr : M.rows = R.flatMap RowGroup.rows) (hc : M.cols = C.flatMap ColGroup.cols)
    (rows : ∀ G ∈ R, allF (rowPlan M x W (within M.ws (M.ds * ed) (M.da * x.den * ed) (en * M.ds * (M.da * x.den)))) G.rows = true)
    (cols : ∀ G ∈ C, colsPlan M x (within M.wb M.db x.den 0) G.cols G.first G.plan = true)
    (chain : chained C 0 = true) (sum : sumsTo ColGroup.plan C z = true) :
    M.toLP.Feasible ((en : Rat) / ed) x.val ∧ M.toLP.obj x.val = M.off + num z / ((M.dc : Rat) * x.den) := by
  obtain ⟨pa, pc, ps, pb⟩ := Model.pos_spec pos
  have px := cast_pos px
  have pe := cast_pos pe
  obtain ⟨h2, hz⟩ := cols_plan (R := WithinNum _ _ _ _) (fun s p q h => within_spec h) cols chain sum
  rw [← hc] at h2 hz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (M.rows_iff fun r => r.1.Within ((en : Rat) / ed) (ev r.2 x.val)).mpr fun b hb => ?_
    rw [hr] at hb
    obtain ⟨G, hG, hb⟩ := List.mem_flatMap.mp hb
    have h1 := rowPlan_spec (R := WithinNum _ _ _ _) (fun s p q h => within_spec h) (allF_spec (rows G hG) b hb)
    refine h1.imp fun i s h => ?_
    unfold WithinNum at h
    simp only [cast_mul] at h
    rw [Model.ev_form_val]
    have pd := Rat.mul_pos pa px
    constructor
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
      exact scale_lo ps pe pd (h.1 l' hl')
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
      exact scale_hi ps pe pd (h.2 l' hl')
  · refine (M.boundList_iff (fun b => b.2.Within 0 (x.val b.1)) 0 _).mpr (h2.imp fun j s h => ?_)
    have one : (0 : Rat) < 1 := by decide
    have z0 : ((0 : Nat) : Rat) = 0 := rfl
    unfold WithinNum at h
    rw [z0] at h
    constructor
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
      have := scale_lo (l := l') (v := num (x.look j)) (e := 0) pb one px (by have := h.1 l' hl'; grind)
      unfold Vec.val; grind
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
      have := scale_hi (l := l') (v := num (x.look j)) (e := 0) pb one px (by have := h.2 l' hl'; grind)
      unfold Vec.val; grind
  · unfold LP.obj
    show M.off + ev (M.costList 0 _) x.val = _
    rw [Model.ev_costList, Model.costSum_val, hz]; grind

/-- **Ray.** The tests give a recession direction and its exact cost. -/
theorem Model.ray {M : Model} {d : Vec} {W z : Nat} {R : List RowGroup} {C : List ColGroup} (pos : M.pos = true)
    (pd : Nat.blt 0 d.den = true) (hr : M.rows = R.flatMap RowGroup.rows) (hc : M.cols = C.flatMap ColGroup.cols)
    (rows : ∀ G ∈ R, allF (rowPlan M d W (cone M.ws)) G.rows = true) (cols : ∀ G ∈ C, colsPlan M d (cone M.wb) G.cols G.first G.ray = true)
    (chain : chained C 0 = true) (sum : sumsTo ColGroup.ray C z = true) :
    M.toLP.Recession d.val ∧ ev M.toLP.cost d.val = num z / ((M.dc : Rat) * d.den) := by
  obtain ⟨pa, pc, ps, pb⟩ := Model.pos_spec pos
  have pd := cast_pos pd
  obtain ⟨h2, hz⟩ := cols_plan (R := ConeNum M.wb) (fun s p q h => cone_spec h) cols chain sum
  rw [← hc] at h2 hz
  have none_iff : ∀ {o : Option Rat} {c : Rat}, o.map (· / c) ≠ none → o ≠ none := by
    intro o c h h'; exact h (by rw [h']; rfl)
  have div_nonneg : ∀ {a c : Rat}, 0 < c → 0 ≤ a → 0 ≤ a / c := fun hc ha => by
    rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hc))
  have div_nonpos : ∀ {a c : Rat}, 0 < c → a ≤ 0 → a / c ≤ 0 := fun {a c} hc ha => by
    have := div_nonneg hc (show 0 ≤ -a by grind)
    grind
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (M.rows_iff fun r => r.1.Cone (ev r.2 d.val)).mpr fun b hb => ?_
    rw [hr] at hb
    obtain ⟨G, hG, hb⟩ := List.mem_flatMap.mp hb
    refine (rowPlan_spec (R := ConeNum M.ws) (fun s p q h => cone_spec h) (allF_spec (rows G hG) b hb)).imp fun i s h => ?_
    rw [Model.ev_form_val]
    exact ⟨fun hn => div_nonneg (Rat.mul_pos pa pd) (h.1 (none_iff hn)), fun hn => div_nonpos (Rat.mul_pos pa pd) (h.2 (none_iff hn))⟩
  · refine (M.boundList_iff (fun b => b.2.Cone (d.val b.1)) 0 _).mpr (h2.imp fun j s h => ?_)
    exact ⟨fun hn => div_nonneg pd (h.1 (none_iff hn)), fun hn => div_nonpos pd (h.2 (none_iff hn))⟩
  · show ev (M.costList 0 _) d.val = _
    rw [Model.ev_costList, Model.costSum_val, hz]; grind

/-! #### Prices -/

/-- The tests on prices with the common denominator `den`. `T` is the table of chunks. The numbers `zr`, `zc` and `N` are the results. -/
structure Model.Priced (M : Model) (w : Widths) (den k2 : Nat) (R : List RowGroup) (C : List ColGroup) (T : List (Nat × Nat)) (zr zc N : Nat) : Prop where
  pos : M.pos = true
  den : Nat.blt 0 den = true
  hr : M.rows = R.flatMap RowGroup.rows
  hc : M.cols = C.flatMap ColGroup.cols
  table : tableOk w.s (chunkTable (R.flatMap RowGroup.pairs)) T = true
  rows : ∀ G ∈ R, G.dual M w = true
  side : sumsTo RowGroup.side R zr = true
  norm : Nat.beq (sumF RowGroup.norm R) N = true
  cols : ∀ G ∈ C, G.dual M w T k2 = true
  chain : chained C 0 = true
  bound : sumsTo ColGroup.bound C zc = true
  count : Nat.ble (sumF RowGroup.count R) (sumF ColGroup.count C) = true

theorem groups_dual {M : Model} {w T k2} {C : List ColGroup} (h : ∀ G ∈ C, G.dual M w T k2 = true) : ∀ {j}, chained C j = true →
    ColsDual M w T k2 j (C.flatMap ColGroup.pairs) (sumL C fun G => num G.bound) := by
  induction C with
  | nil => intro j _; exact ColsDual.nil M w T k2 j
  | cons G C ih =>
    intro j hj
    obtain ⟨a, b⟩ := sel_and (show sel (Nat.beq G.first j) (chained C (j + sumF cntK G.cols)) false = true from hj)
    have a := Nat.eq_of_beq_eq_true a
    obtain ⟨c1, c2⟩ := sel_and (h G (by simp))
    obtain ⟨c2, _⟩ := sel_and c2
    have c := colsDual_spec c1 (isNum_spec c2)
    rw [a] at c
    rw [List.flatMap_cons, sumL_cons]
    refine c.append ?_
    have ih := ih (fun K hK => h K (by simp [hK])) b
    rw [sumF_eq, show natL G.cols cntK = (unpack M.wc G.cols).length from (unpack_length _ _).symm] at ih
    rw [show G.pairs.map Prod.fst = G.cols from zipD_fst _ _ _]; exact ih

theorem natL_flatMap {α β : Type} (L : List α) (g : α → List β) (f : β → Nat) : natL (L.flatMap g) f = natL L fun V => natL (g V) f := by
  induction L with
  | nil => rfl
  | cons V L ih => rw [List.flatMap_cons, natL_append, natL_cons, ih]

theorem Model.Priced.main {M : Model} {w : Widths} {den k2 zr zc N : Nat} {R C T} (h : M.Priced w den k2 R C T zr zc N) {e : Rat}
    {x : Nat → Rat} (hx : M.toLP.Feasible e x) :
    num zc / M.db + M.da * (num zr / M.ds - e * N) ≤ k2 * M.costSum x 0 (unpack M.wc M.cols) := by
  obtain ⟨pa, pc, ps, pb⟩ := Model.pos_spec h.pos
  obtain ⟨tab, ts⟩ := tableOk_spec h.table
  -- rows
  have r1 : (M.da : Rat) * (num zr / M.ds - e * N) ≤ sumL (R.flatMap RowGroup.pairs) (M.paid w.wy x) := by
    rw [sumsTo_spec h.side, ← Nat.eq_of_beq_eq_true h.norm, sumF_eq, natL_cast, sumL_flatMap]
    have : ∀ A B : Rat, (M.da : Rat) * (A / M.ds - e * B) = M.da / M.ds * A + -e * M.da * B := fun A B => by grind
    rw [this, ← sumL_mul, ← sumL_mul, ← sumL_add]
    refine sumL_le fun G hG => ?_
    obtain ⟨a, _⟩ := sel_and (h.rows G hG)
    have := rowsDual_spec pa a (x := x) (e := e) fun p hp => (M.rows_iff fun r => r.1.Within e (ev r.2 x)).mp hx.1 p.1 (by
      rw [h.hr]
      refine List.mem_flatMap.mpr ⟨G, hG, ?_⟩
      rw [← zipD_fst (nat_lit 0) G.rows G.prices]; exact List.mem_map_of_mem hp)
    grind
  -- both double sums run over all places
  have s1 : sumL (R.flatMap RowGroup.pairs) (M.paid w.wy x) = sumL (places w.s 0 T) (placeTerm M w T x) := by
    rw [show sumL (places w.s 0 T) (placeTerm M w T x) = _ from sum_places M w.s w.wy T x ts T 0 rfl, ← tab, chunkTable]
    generalize R.flatMap RowGroup.pairs = L
    rw [sumL_flatMap]
    refine sumL_congr fun p _ => ?_
    rw [sumL_map]; unfold Model.paid unpack; rw [sumL_flatMap]
  obtain ⟨asc, ok, r2⟩ := groups_dual h.cols h.chain
  have hp : (allPlaces w (C.flatMap ColGroup.pairs)).Perm (places w.s 0 T) := by
    refine perm_of_nodup asc.nodup (fun p hp => mem_places (Nat.zero_le _) (by rw [Nat.sub_zero]; exact ok p hp)) ?_
    have c := Nat.le_of_ble_eq_true h.count
    have a : natL (places w.s 0 T) (fun _ => 1) = (places w.s 0 T).length := by
      generalize places w.s 0 T = L; induction L with
      | nil => rfl
      | cons V L ih => rw [natL_cons, ih, List.length_cons]; omega
    rw [places_length, ← tab, chunkTable, natL_flatMap, natL_flatMap]
    have b : (allPlaces w (C.flatMap ColGroup.pairs)).length = natL C fun G => natL G.pairs fun p => (unpack w.wp p.2).length := by
      unfold allPlaces
      rw [← natL_flatMap]
      generalize C.flatMap ColGroup.pairs = L; induction L with
      | nil => rfl
      | cons V L ih => rw [List.flatMap_cons, List.length_append, natL_cons, ih]
    rw [b]
    have c1 : natL C (fun G => natL G.pairs fun p => (unpack w.wp p.2).length) = sumF ColGroup.count C := by
      rw [sumF_eq]
      refine natL_congr fun G hG => ?_
      obtain ⟨_, d⟩ := sel_and (h.cols G hG)
      obtain ⟨_, d⟩ := sel_and d
      rw [← Nat.eq_of_beq_eq_true d, sumF_eq]
      exact natL_congr fun p _ => by rw [unpack_length, sumF_eq]; rfl
    have c2 : natL R (fun G => natL G.pairs fun p => natL (p.1.entries.map fun N => (N, p.2)) fun e => cnt e.1) = sumF RowGroup.count R := by
      rw [sumF_eq]
      refine natL_congr fun G hG => ?_
      obtain ⟨_, d⟩ := sel_and (h.rows G hG)
      rw [← Nat.eq_of_beq_eq_true d, sumF_eq]
      have : natL G.pairs (fun p => natL (p.1.entries.map fun N => (N, p.2)) fun e => cnt e.1) = natL G.pairs fun p => natL p.1.entries cnt :=
        natL_congr fun p _ => natL_map _ _ _
      rw [this, ← natL_map G.pairs Prod.fst fun b => natL b.entries cnt, show G.pairs.map Prod.fst = G.rows from zipD_fst _ _ _]
      exact natL_congr fun b _ => by rw [sumF_eq]; rfl
    rw [c1, c2]; exact c
  have cl : (C.flatMap ColGroup.pairs).map Prod.fst = M.cols := by
    rw [h.hc, List.map_flatMap]; congr 1; funext G; exact zipD_fst _ _ _
  rw [cl] at r2
  have r2 := r2 x ((M.boundList_iff (fun b => b.2.Within 0 (x b.1)) 0 _).mp hx.2)
  rw [← sumsTo_spec h.bound, sumL_perm hp, ← s1] at r2
  grind

/-- **Lower bound for every widening `e`.** `D_0 - e * norm1(y)` is at most the cost of every plan. -/
theorem Model.Priced.lower {M : Model} {w : Widths} {den k2 zr zc N : Nat} {R C T} (h : M.Priced w den k2 R C T zr zc N)
    (hk : Nat.beq (Nat.mul M.dc k2) (Nat.mul den M.da) = true) {e : Rat} {x : Nat → Rat} (hx : M.toLP.Feasible e x) :
    M.off + num zr / ((M.ds : Rat) * den) + num zc / ((M.db : Rat) * den * M.da) - e * (N / (den : Rat)) ≤ M.toLP.obj x := by
  obtain ⟨pa, pc, ps, pb⟩ := Model.pos_spec h.pos
  have py := cast_pos h.den
  have a := h.main hx
  have k : (M.dc : Rat) * k2 = den * M.da := by rw [← cast_mul, ← cast_mul]; exact congrArg _ (Nat.eq_of_beq_eq_true hk)
  show _ ≤ M.off + ev (M.costList 0 _) x
  rw [Model.ev_costList]
  generalize M.costSum x 0 _ = S at a ⊢
  have p := Rat.mul_pos py pa
  have b := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt (Rat.inv_pos.mpr p))
  have c1 : ((den : Rat) * M.da)⁻¹ * (k2 * S) = S / M.dc := by rw [← k]; grind
  have c2 : ((den : Rat) * M.da)⁻¹ * (num zc / M.db + M.da * (num zr / M.ds - e * N)) =
      num zr / ((M.ds : Rat) * den) + num zc / ((M.db : Rat) * den * M.da) - e * (N / (den : Rat)) := by grind
  rw [c1, c2] at b
  grind

/-- **Farkas.** With cost weight 0 the same tests show that no plan exists for any widening below `eps`. -/
theorem Model.Priced.infeasible {M : Model} {w : Widths} {den zr zc N : Nat} {R C T} (h : M.Priced w den 0 R C T zr zc N)
    (hN : Nat.blt 0 N = true) {e : Rat} (he : e < (num zr / M.ds + num zc / ((M.db : Rat) * M.da)) / N) (x : Nat → Rat) :
    ¬M.toLP.Feasible e x := by
  intro hx
  obtain ⟨pa, pc, ps, pb⟩ := Model.pos_spec h.pos
  have pn := cast_pos hN
  have a := h.main hx
  have z0 : ((0 : Nat) : Rat) = 0 := rfl
  rw [z0] at a
  have b := Rat.mul_pos (show 0 < (num zr / M.ds + num zc / ((M.db : Rat) * M.da)) / N - e by grind) (Rat.mul_pos pn pa)
  have c : ((num zr / M.ds + num zc / ((M.db : Rat) * M.da)) / N - e) * ((N : Rat) * M.da) =
      num zc / M.db + M.da * (num zr / M.ds - e * N) := by grind
  grind

/-- All groups of a list, from the theorems about each one -/
def All {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: L => P a ∧ All P L
theorem All.mem {α : Type} {P : α → Prop} {L : List α} (h : All P L) : ∀ a ∈ L, P a := by
  induction L with
  | nil => simp
  | cons b L ih => intro a ha; rcases List.mem_cons.mp ha with rfl | ha; exact h.1; exact ih h.2 a ha
theorem All.flat {α : Type} {P : α → Prop} {L : List (List α)} (h : All (All P) L) : ∀ a ∈ L.flatten, P a := by
  intro a ha
  obtain ⟨K, hK, ha⟩ := List.mem_flatten.mp ha
  exact (h.mem K hK).mem a ha

-- PART end

end Excert
