import ExcertCore

/-! Certificates in many modules, with a denominator for each part of a vector.

   A certificate is cut into modules that Lean checks at the same time. Every theorem of a group says something about the LP itself:
   `RowsOK`, `ColsOK`, `RowPiece` and `ColPiece` do not mention a program. So the modules can be put together with a few short theorems.

   A vector is a table of segments. Each segment has its own width and its own denominator. A test takes a multiple `L` of the
   denominators that it meets. One long denominator then costs something only in the few rows that need it.

   `Excert.Model.toLP`, `Excert.LP.Feasible` and `Excert.LP.obj` are the ones of `ExcertCore`. Nothing here changes a statement. -/

namespace Excert

/-! ### Helpers for the kernel -/

/-- `f c`. The kernel first computes the number `c`, so it finds `f c` again in its cache, however `c` was written. -/
noncomputable def litF {α : Type} (f : Nat → α) (c : Nat) : α := Nat.rec (f (nat_lit 0)) (fun n _ => f (Nat.succ n)) c
theorem litF_eq {α : Type} (f : Nat → α) (c : Nat) : litF f c = f c := by cases c <;> rfl

theorem shr_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b

/-- `t` if `n = 0`, else `e` -/
noncomputable def ifZ (n t e : Nat) : Nat := Bool.rec e t (Nat.beq n (nat_lit 0))
theorem ifZ_eq (n t e : Nat) : ifZ n t e = if n = 0 then t else e := by
  unfold ifZ
  cases h : Nat.beq n 0
  · rw [ite_eq_right (fun a => by rw [a] at h; exact absurd h (by decide))]
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]

/-- A term that breaks a rule carries a multiple of `B`. A sum below `B` therefore breaks no rule. -/
theorem natL_poison {α : Type} {L : List α} {f A v : α → Nat} {B : Nat} (e : ∀ V ∈ L, f V = A V + v V * B) (h : natL L f < B) :
    (∀ V ∈ L, v V = 0) ∧ natL L f = natL L A := by
  induction L with
  | nil => exact ⟨by simp, rfl⟩
  | cons V L ih =>
    have e1 := e V (by simp)
    rw [natL_cons] at h
    obtain ⟨a, b⟩ := ih (fun W hW => e W (by simp [hW])) (by omega)
    have z : v V = 0 := by
      rcases Nat.eq_zero_or_pos (v V) with z | z
      · exact z
      · have := Nat.mul_le_mul_right B z; omega
    refine ⟨fun W hW => ?_, ?_⟩
    · rcases List.mem_cons.mp hW with rfl | hW
      · exact z
      · exact a W hW
    · rw [natL_cons, natL_cons, b, e1, z]; omega

/-! Fields of a number one after the other. Each step takes the lowest field and drops it, so a field costs two operations. -/

/-- Field `t` of `w` bits, counted from bit 0 -/
def strm (w N t : Nat) : Nat := N / 2 ^ (w * t) % 2 ^ w
theorem strm_zero (w N : Nat) : strm w N 0 = N % 2 ^ w := by unfold strm; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
theorem strm_succ (w N t : Nat) : strm w N (t + 1) = strm w (N / 2 ^ w) t := by
  unfold strm; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show w * (t + 1) = w + w * t by rw [Nat.mul_succ]; omega]
theorem strm_lt (w N t : Nat) : strm w N t < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
theorem fld_strm (w N o t : Nat) : fld w N (o + t) = strm w (N / 2 ^ (16 + w * o)) t := by
  unfold fld strm; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 16 + w * (o + t) = 16 + w * o + w * t by rw [Nat.mul_add]; omega]
theorem fields_strm (w N : Nat) : fields w N = (List.range (cnt N)).map (strm w (N / 2 ^ 16)) := by
  unfold fields; exact List.map_congr_left fun t _ => by have := fld_strm w N 0 t; rwa [Nat.zero_add, Nat.mul_zero] at this
/-- The two halves of a field of `W + W` bits -/
theorem strm_pair (W S t : Nat) : strm (W + W) S t % 2 ^ W = lane W S (2 * t) ∧ strm (W + W) S t / 2 ^ W = lane W S (2 * t + 1) := by
  have e : ∀ k, lane W S k = S / 2 ^ (W * k) % 2 ^ W := fun k => by show Nat.shiftRight S (W * k) % 2 ^ W = _; rw [shr_eq]
  unfold strm
  rw [e, e, Nat.pow_add 2 W W, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show (W + W) * t = W * (2 * t) by rw [Nat.add_mul, ← Nat.mul_add, ← Nat.two_mul], show W * (2 * t) + W = W * (2 * t + 1) by rw [Nat.mul_succ]]
  exact ⟨rfl, rfl⟩

/-- The fields of the chunk `N` without its count. Lean hashes a number by its last 64 bits, and many chunks begin alike. The kernel would then compare
long terms with each other. `h` is any number whose term differs from chunk to chunk. It does not change the value. -/
noncomputable def body (N h : Nat) : Nat := Nat.shiftRight N (Nat.add (nat_lit 16) (Nat.sub h h))
theorem body_eq (N h : Nat) : body N h = N / 2 ^ 16 := by
  show Nat.shiftRight N (16 + (h - h)) = _; rw [Nat.sub_self, Nat.add_zero, shr_eq]
theorem natL_range_succ (f : Nat → Nat) (k : Nat) : natL (List.range (k + 1)) f = f 0 + natL (List.range k) fun t => f (t + 1) := by
  rw [List.range_succ_eq_map, natL_cons, natL_map]
/-- `f` summed over the lowest `k` fields. `P` is `2 ^ w`. -/
noncomputable def scan (w P : Nat) (f : Nat → Nat) (k : Nat) : Nat → Nat :=
  Nat.rec (fun _ => (nat_lit 0)) (fun _ ih N => Nat.add (f (Nat.mod N P)) (ih (Nat.shiftRight N w))) k
theorem scan_eq (w : Nat) (f : Nat → Nat) (k N : Nat) : scan w (2 ^ w) f k N = natL (List.range k) fun t => f (strm w N t) := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih =>
    show f (N % 2 ^ w) + scan w (2 ^ w) f k (Nat.shiftRight N w) = _
    rw [ih, natL_range_succ, strm_zero, shr_eq]; simp only [strm_succ]
/-- The same for two numbers at once -/
noncomputable def scan2 (w P v Q : Nat) (f : Nat → Nat → Nat) (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun _ _ => (nat_lit 0)) (fun _ ih N U => Nat.add (f (Nat.mod N P) (Nat.mod U Q)) (ih (Nat.shiftRight N w) (Nat.shiftRight U v))) k
theorem scan2_eq (w v : Nat) (f : Nat → Nat → Nat) (k N U : Nat) :
    scan2 w (2 ^ w) v (2 ^ v) f k N U = natL (List.range k) fun t => f (strm w N t) (strm v U t) := by
  induction k generalizing N U with
  | zero => rfl
  | succ k ih =>
    show f (N % 2 ^ w) (U % 2 ^ v) + scan2 w (2 ^ w) v (2 ^ v) f k (Nat.shiftRight N w) (Nat.shiftRight U v) = _
    rw [ih, natL_range_succ, strm_zero, strm_zero, shr_eq, shr_eq]; simp only [strm_succ]

/-! ### Vectors in segments -/

/-- Signed fields of `w` bits over the denominator `den` -/
structure Seg where
  w : Nat
  den : Nat
  tab : Nat
noncomputable def Seg.val (s : Seg) (t : Nat) : Rat := num (fld s.w s.tab t) / (s.den : Rat)
noncomputable def Seg.zero : Seg := ⟨nat_lit 0, nat_lit 1, nat_lit 0⟩

/-- `2^b` columns in a segment, `2^h` segments in a piece -/
structure Plan where
  b : Nat
  h : Nat
  tab : List (List Seg)
noncomputable def Plan.seg (x : Plan) (c : Nat) : Seg := nth Seg.zero (nth [] x.tab (c / 2 ^ x.h)) (c % 2 ^ x.h)
/-- The same for the kernel. It walks along each list only once, because every list and every place stands in the term as a computed number. -/
noncomputable def Plan.segK (x : Plan) (c : Nat) : Seg :=
  Seg.rec (motive := fun _ => Seg) (fun w d t => ⟨w, d, t⟩) (litF (fun a => litF (fun i => nth Seg.zero (nth [] x.tab a) i) (Nat.mod c (Nat.pow (nat_lit 2) x.h)))
    (Nat.shiftRight c x.h))
theorem Plan.segK_eq (x : Plan) (c : Nat) : x.segK c = x.seg c := by
  unfold Plan.segK Plan.seg; rw [litF_eq, litF_eq, shr_eq]
  show Seg.rec (motive := fun _ => Seg) _ (nth Seg.zero (nth [] x.tab (c / 2 ^ x.h)) (c % 2 ^ x.h)) = _
  generalize nth Seg.zero (nth [] x.tab (c / 2 ^ x.h)) (c % 2 ^ x.h) = s; cases s; rfl
/-- The numerator of entry `j`, its denominator and its value -/
noncomputable def Plan.look (x : Plan) (j : Nat) : Nat := fld (x.seg (j / 2 ^ x.b)).w (x.seg (j / 2 ^ x.b)).tab (j % 2 ^ x.b)
noncomputable def Plan.den (x : Plan) (j : Nat) : Nat := (x.seg (j / 2 ^ x.b)).den
noncomputable def Plan.val (x : Plan) (j : Nat) : Rat := num (x.look j) / (x.den j : Rat)

/-- `num n / d` as a signed numerator over the multiple `L` of `d` -/
def scaled (L d n : Nat) : Nat := 2 * (n / 2 * (L / d)) + n % 2
theorem scaled_half (L d n) : scaled L d n / 2 = n / 2 * (L / d) := by unfold scaled; omega
theorem scaled_mod (L d n) : scaled L d n % 2 = n % 2 := by unfold scaled; omega
theorem pos_of_dvd {L d : Nat} (hL : 0 < L) (h : L % d = 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with z | z
  · rw [z, Nat.mod_zero] at h; omega
  · exact z
theorem scaled_num {L d : Nat} (n : Nat) (hL : 0 < L) (h : L % d = 0) : num (scaled L d n) = L * (num n / (d : Rat)) := by
  have hd : (0 : Rat) < d := Rat.natCast_pos.mpr (pos_of_dvd hL h)
  have e : (L : Rat) = d * (L / d : Nat) := by
    rw [← cast_mul]; exact congrArg _ (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
  unfold num
  rw [scaled_half, scaled_mod, cast_mul, e]
  split <;> grind
theorem scaled_zero (L d) : scaled L d 0 = 0 := by simp [scaled]
theorem scaled_lt {L d n G : Nat} (h : n / 2 * (L / d) / 2 ^ G = 0) : scaled L d n < 2 ^ (G + 1) := by
  have := Nat.lt_of_div_eq_zero (Nat.two_pow_pos G) h
  unfold scaled; rw [Nat.pow_succ]
  generalize n / 2 * (L / d) = q at *; generalize 2 ^ G = B at *; omega

/-- What breaks the rules for a factor: `L` is no multiple of the denominator `d`, or a number of `w` bits times `L / d` is too long. The kernel
computes it once for each segment. -/
noncomputable def badK (L G w d : Nat) : Nat := Nat.add (Nat.mod L d) (Nat.shiftRight (Nat.mul (Nat.pow (nat_lit 2) w) (Nat.div L d)) G)
theorem badK_spec {L G w d : Nat} (h : badK L G w d = 0) : L % d = 0 ∧ ∀ n, n < 2 ^ w → scaled L d n < 2 ^ (G + 1) := by
  have h : L % d + 2 ^ w * (L / d) / 2 ^ G = 0 := by rw [← shr_eq]; exact h
  obtain ⟨a, b⟩ := Nat.add_eq_zero_iff.mp h
  refine ⟨a, fun n hn => scaled_lt (Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (Nat.lt_of_div_eq_zero (Nat.two_pow_pos G) b)))⟩
  omega
theorem mag_scaled (a L d n : Nat) : mag a (scaled L d n) = a / 2 * (n / 2 * (L / d)) := by rw [mag_eq, scaled_half]
theorem sgn_scaled (a L d n : Nat) : sgn a (scaled L d n) = (a + n) % 2 := by
  rw [sgn_eq, Nat.add_mod, scaled_mod, ← Nat.add_mod]

/-! ### Rows of a plan -/

/-- Every row of the blocks lies within its sides at the point `v`, after each side moves outward by `e`. -/
def RowsOK (M : Model) (v : Nat → Rat) (e : Rat) (B : List RowBlock) : Prop :=
  ∀ b ∈ B, AllFrom (fun i s => (sideOf M.ws M.ds s).Within e (ev (M.form (unpack M.wv b.entries) i) v)) 0 (fields (M.ws + M.ws) b.sides)
theorem RowsOK.append {M v e A B} (h1 : RowsOK M v e A) (h2 : RowsOK M v e B) : RowsOK M v e (A ++ B) := fun b hb =>
  (List.mem_append.mp hb).elim (h1 b) (h2 b)

/-- The products of the entries with the plan in units of `1 / L`, in lanes by the row and the sign. An entry with the value 0 costs little. The number
of a segment is computed first (`Nat.rec`), so the kernel finds a segment again in its cache. Values that are used more than once are written out each
time: the kernel finds them too, and a local name would cost a copy of the term. -/
noncomputable def rowSum (M : Model) (x : Plan) (W G L B : Nat) (E : List Nat) : Nat :=
  sumF (fun N => scan M.wv (Nat.pow (nat_lit 2) M.wv) (fun V => Seg.rec (motive := fun _ => Nat) (fun w d u =>
      ifZ (Nat.mod (Nat.shiftRight u (Nat.add (nat_lit 16) (Nat.mul w (Nat.mod (Nat.shiftRight V (Nat.add M.wa M.wi)) (Nat.pow (nat_lit 2) x.b))))) (Nat.pow (nat_lit 2) w)) (nat_lit 0) (Nat.add
        (Nat.shiftLeft (Nat.mul (Nat.shiftRight (Nat.mod V (Nat.pow (nat_lit 2) M.wa)) (nat_lit 1)) (Nat.mul (Nat.shiftRight
            (Nat.mod (Nat.shiftRight u (Nat.add (nat_lit 16) (Nat.mul w (Nat.mod (Nat.shiftRight V (Nat.add M.wa M.wi)) (Nat.pow (nat_lit 2) x.b))))) (Nat.pow (nat_lit 2) w)) (nat_lit 1)) (Nat.div L d)))
          (Nat.mul W (Nat.add (Nat.mul (nat_lit 2) (Nat.mod (Nat.shiftRight V M.wa) (Nat.pow (nat_lit 2) M.wi)))
            (Nat.mod (Nat.add (Nat.mod V (Nat.pow (nat_lit 2) M.wa))
              (Nat.mod (Nat.shiftRight u (Nat.add (nat_lit 16) (Nat.mul w (Nat.mod (Nat.shiftRight V (Nat.add M.wa M.wi)) (Nat.pow (nat_lit 2) x.b))))) (Nat.pow (nat_lit 2) w))) (nat_lit 2)))))
        (Nat.mul (badK L G w d) B)))
    (Nat.rec (motive := fun _ => Seg) (x.segK (nat_lit 0)) (fun c _ => x.segK (Nat.succ c)) (Nat.shiftRight V (Nat.add (Nat.add M.wa M.wi) x.b)))) (cntK N) (Nat.shiftRight N (nat_lit 16))) E
theorem rowSum_eq (M : Model) (x : Plan) (W G L B : Nat) (E : List Nat) : rowSum M x W G L B E = natL (unpack M.wv E) fun V =>
    mag (M.coef V) (scaled L (x.den (M.col V)) (x.look (M.col V))) *
        2 ^ (W * (2 * M.row V + sgn (M.coef V) (scaled L (x.den (M.col V)) (x.look (M.col V))))) +
      (if x.look (M.col V) = 0 then 0 else badK L G (x.seg (M.col V / 2 ^ x.b)).w (x.den (M.col V))) * B := by
  rw [natL_unpack, rowSum, sumF_eq]
  refine natL_congr fun N _ => ?_
  rw [show ∀ f : Nat → Nat, scan M.wv (Nat.pow 2 M.wv) f (cntK N) (Nat.shiftRight N 16) = _ from fun f => scan_eq _ f _ _, fields_strm, natL_map, shr_eq]
  refine natL_congr fun t _ => ?_
  generalize strm M.wv (N / 2 ^ 16) t = V
  have lit : ∀ c, (Nat.rec (motive := fun _ => Seg) (x.segK (nat_lit 0)) (fun c _ => x.segK (Nat.succ c)) c : Seg) = x.seg c := fun c => by
    cases c <;> exact x.segK_eq _
  rw [lit, show Nat.shiftRight V (Nat.add (Nat.add M.wa M.wi) x.b) = M.col V / 2 ^ x.b by
    rw [shr_eq]; show V / 2 ^ (M.wa + M.wi + x.b) = _; rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]; rfl]
  rcases hs : x.seg (M.col V / 2 ^ x.b) with ⟨w, d, u⟩
  have e1 : Nat.shiftRight u (16 + w * (Nat.shiftRight V (M.wa + M.wi) % 2 ^ x.b)) % 2 ^ w = x.look (M.col V) := by
    unfold Plan.look; rw [hs, shr_eq, shr_eq]; rfl
  have e2 : x.den (M.col V) = d := by unfold Plan.den; rw [hs]
  rw [e2]
  show ifZ (Nat.shiftRight u (16 + w * (Nat.shiftRight V (M.wa + M.wi) % 2 ^ x.b)) % 2 ^ w) 0
    ((Nat.shiftRight (M.coef V) 1 * (Nat.shiftRight (Nat.shiftRight u (16 + w * (Nat.shiftRight V (M.wa + M.wi) % 2 ^ x.b)) % 2 ^ w) 1 * (L / d))) <<<
      (W * (2 * (Nat.shiftRight V M.wa % 2 ^ M.wi) + (M.coef V + Nat.shiftRight u (16 + w * (Nat.shiftRight V (M.wa + M.wi) % 2 ^ x.b)) % 2 ^ w) % 2)) +
      badK L G w d * B) = _
  rw [e1, ifZ_eq]
  by_cases z : x.look (M.col V) = 0
  · rw [ite_eq_left z, ite_eq_left z, z, scaled_zero, mag_eq]; simp
  · rw [ite_eq_right z, ite_eq_right z, mag_scaled, sgn_scaled]
    rw [Nat.shiftLeft_eq, shr_eq, shr_eq, shr_eq]; rfl

/-- The positive and the negative part of the signed number `c`, times `k` -/
noncomputable def posK (c k : Nat) : Nat := Nat.mul (Nat.mul (Nat.shiftRight c (nat_lit 1)) (Nat.sub (nat_lit 1) (Nat.mod c (nat_lit 2)))) k
noncomputable def negK (c k : Nat) : Nat := Nat.mul (Nat.mul (Nat.shiftRight c (nat_lit 1)) (Nat.mod c (nat_lit 2))) k
theorem posK_sub (c k : Nat) : (posK c k : Rat) - negK c k = num c * k := by
  have e1 : posK c k = c / 2 * (1 - c % 2) * k := by unfold posK; rw [shr_eq]; rfl
  have e2 : negK c k = c / 2 * (c % 2) * k := by unfold negK; rw [shr_eq]; rfl
  rw [e1, e2]
  unfold num
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · rw [ite_eq_left h, h, Nat.sub_zero, Nat.mul_one, Nat.mul_zero, Nat.zero_mul, cast_mul]; show _ - ((0 : Nat) : Rat) = _
    rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
  · rw [ite_eq_right (by omega), h, Nat.sub_self, Nat.mul_one, Nat.mul_zero, Nat.zero_mul, cast_mul]; show ((0 : Nat) : Rat) - _ = _
    rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind

/-- 0 if `p - q` lies within the sides `r`, whose numbers are multiples of `1 / kz`, up to `ke`. The numbers that belong to the sides alone are computed
once for equal sides. -/
noncomputable def gapB (w kz ke r p q : Nat) : Nat :=
  litF (fun r => Nat.add
      (Nat.mul (Nat.mod (loF w r) (nat_lit 2)) (Nat.sub (Nat.add (posK (Nat.shiftRight (loF w r) (nat_lit 1)) kz) q) (Nat.add p (Nat.add (negK (Nat.shiftRight (loF w r) (nat_lit 1)) kz) ke))))
      (Nat.mul (Nat.mod (hiF w r) (nat_lit 2)) (Nat.sub (Nat.add p (negK (Nat.shiftRight (hiF w r) (nat_lit 1)) kz)) (Nat.add q (Nat.add (posK (Nat.shiftRight (hiF w r) (nat_lit 1)) kz) ke))))) r
theorem gapB_spec {w kz ke r p q : Nat} (h : gapB w kz ke r p q = 0) : (∀ l, opt (low w r) = some l → l * kz ≤ (p : Rat) - q + ke) ∧
    ∀ u, opt (low w (r / 2 ^ w)) = some u → (p : Rat) - q ≤ u * kz + ke := by
  unfold gapB at h
  rw [litF_eq, loF_eq, hiF_eq, shr_eq (low w r), shr_eq (low w (r / 2 ^ w))] at h
  obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp h
  have odd : ∀ {f : Nat} {l : Rat}, opt f = some l → f % 2 = 1 ∧ num (f / 2) = l := by
    intro f l e
    unfold opt at e
    by_cases z : f % 2 = 0
    · rw [ite_eq_left z] at e; cases e
    · rw [ite_eq_right z] at e; exact ⟨by omega, Option.some.inj e⟩
  constructor
  · intro l hl
    obtain ⟨o, e⟩ := odd hl
    have h1 : low w r % 2 * (posK (low w r / 2) kz + q - (p + (negK (low w r / 2) kz + ke))) = 0 := h1
    rw [o, Nat.one_mul] at h1
    have c : ((posK (low w r / 2) kz + q : Nat) : Rat) ≤ (p + (negK (low w r / 2) kz + ke) : Nat) := Rat.natCast_le_natCast.mpr (Nat.le_of_sub_eq_zero h1)
    have s := posK_sub (low w r / 2) kz
    rw [cast_add, cast_add, cast_add] at c
    rw [← e]; grind
  · intro l hl
    obtain ⟨o, e⟩ := odd hl
    have h2 : low w (r / 2 ^ w) % 2 * (p + negK (low w (r / 2 ^ w) / 2) kz - (q + (posK (low w (r / 2 ^ w) / 2) kz + ke))) = 0 := h2
    rw [o, Nat.one_mul] at h2
    have c : ((p + negK (low w (r / 2 ^ w) / 2) kz : Nat) : Rat) ≤ (q + (posK (low w (r / 2 ^ w) / 2) kz + ke) : Nat) := Rat.natCast_le_natCast.mpr (Nat.le_of_sub_eq_zero h2)
    have s := posK_sub (low w (r / 2 ^ w) / 2) kz
    rw [cast_add, cast_add, cast_add] at c
    rw [← e]; grind
/-- The same for the two lanes `s` of an activity in units of `1 / kp` -/
noncomputable def gapK (w W kp kz ke r s : Nat) : Nat := gapB w kz ke r (Nat.mul (Nat.mod s (Nat.pow (nat_lit 2) W)) kp) (Nat.mul (Nat.shiftRight s W) kp)
theorem gapK_spec {w W kp kz ke r s : Nat} (h : gapK w W kp kz ke r s = 0) : WithinNum w kp kz ke r (((s % 2 ^ W : Nat) : Rat) - (s / 2 ^ W : Nat)) := by
  have h : gapB w kz ke r (s % 2 ^ W * kp) (s / 2 ^ W * kp) = 0 := by rw [← shr_eq s]; exact h
  obtain ⟨a, b⟩ := gapB_spec h
  rw [cast_mul, cast_mul] at a b
  exact ⟨fun l hl => by have := a l hl; grind, fun l hl => by have := b l hl; grind⟩

/-- The test of a block: no entry breaks a rule, no lane overflows, and every row lies within its sides. -/
noncomputable def rowTest (M : Model) (x : Plan) (W G L kp kz ke : Nat) (b : RowBlock) : Bool :=
  (fun B => (fun T => sel (Nat.ble (Nat.mul (sumF cntK b.entries) (Nat.pow (nat_lit 2) (Nat.add M.wa (Nat.succ G)))) (Nat.pow (nat_lit 2) W))
      (sel (Nat.blt T B) (Nat.beq (scan2 (Nat.add M.ws M.ws) (Nat.pow (nat_lit 2) (Nat.add M.ws M.ws)) (Nat.add W W) (Nat.pow (nat_lit 2) (Nat.add W W))
        (gapK M.ws W kp kz ke) (cntK b.sides) (body b.sides T) T) (nat_lit 0)) false) false)
    (rowSum M x W G L B b.entries)) (Nat.pow (nat_lit 2) (Nat.mul W (Nat.mul (nat_lit 2) (cntK b.sides))))

/-- The sizes of a test: a multiple `L` of the denominators, the bits `G` of a scaled number, and the bits `W` of a lane -/
structure Size where
  L : Nat
  G : Nat
  W : Nat
/-- The test of a list of blocks. `en / ed` is the widening of the sides. Each block has sizes of its own. -/
noncomputable def rowsTest (M : Model) (x : Plan) (en ed : Nat) (S : List Size) (B : List RowBlock) : Bool :=
  allF (fun p => sel (Nat.blt (nat_lit 0) (Nat.mul (Nat.mul M.da M.ds) (Nat.mul p.2.L ed)))
    (rowTest M x p.2.W p.2.G p.2.L (Nat.mul M.ds ed) (Nat.mul (Nat.mul M.da p.2.L) ed) (Nat.mul (Nat.mul en M.ds) (Nat.mul M.da p.2.L)) p.1) false)
    (zipD ⟨nat_lit 0, nat_lit 0, nat_lit 0⟩ B S)

theorem pos4 {a b c d : Nat} (h : Nat.blt 0 (Nat.mul (Nat.mul a b) (Nat.mul c d)) = true) : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  have h : 0 < a * b * (c * d) := Nat.le_of_ble_eq_true h
  refine ⟨Nat.pos_of_ne_zero fun z => ?_, Nat.pos_of_ne_zero fun z => ?_, Nat.pos_of_ne_zero fun z => ?_, Nat.pos_of_ne_zero fun z => ?_⟩ <;>
    (rw [z] at h; simp at h)

theorem rowsTest_spec {M : Model} {x : Plan} {en ed : Nat} {S : List Size} {B : List RowBlock} (h : rowsTest M x en ed S B = true) :
    RowsOK M x.val ((en : Rat) / ed) B := by
  intro b hb
  obtain ⟨⟨b', q⟩, hq, rfl⟩ := List.mem_map.mp (show b ∈ (zipD ⟨0, 0, 0⟩ B S).map Prod.fst by rw [zipD_fst]; exact hb)
  have h := allF_spec h _ hq
  clear hq hb
  obtain ⟨L, G, W⟩ := q
  obtain ⟨p, h⟩ := sel_and h
  obtain ⟨pa, ps, pL, pe⟩ := pos4 p
  obtain ⟨h1, h2⟩ := sel_and h
  show AllFrom _ 0 (fields (M.ws + M.ws) b'.sides)
  rename RowBlock => b
  obtain ⟨h2, h3⟩ := sel_and h2
  have h1 : sumF cntK b.entries * 2 ^ (M.wa + (G + 1)) ≤ 2 ^ W := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  rw [sumF_eq] at h1
  rw [rowSum_eq] at h2 h3
  obtain ⟨z, e⟩ := natL_poison (fun V _ => rfl) h2
  rw [e] at h3
  have h3 : scan2 (M.ws + M.ws) (2 ^ (M.ws + M.ws)) (W + W) (2 ^ (W + W)) _ (cnt b.sides) _ _ = 0 := Nat.eq_of_beq_eq_true h3
  rw [scan2_eq, body_eq] at h3
  have hb' : natL (unpack M.wv b.entries) (fun V => mag (M.coef V) (scaled L (x.den (M.col V)) (x.look (M.col V)))) < 2 ^ W := by
    refine natL_lt (B := 2 ^ (M.wa + (G + 1))) (fun V hV => mag_lt (M.coef_lt V) ?_) (by rw [unpack_length]; exact h1) (Nat.two_pow_pos _)
    by_cases n : x.look (M.col V) = 0
    · rw [n, scaled_zero]; exact Nat.two_pow_pos _
    · have := z V hV; rw [ite_eq_right n] at this
      exact (badK_spec this).2 _ (fld_lt _ _ _)
  refine allFrom_fields.mpr fun r hr => ?_
  have w := gapK_spec (natL_zero h3 r (List.mem_range.mpr hr))
  rw [(strm_pair _ _ _).1, (strm_pair _ _ _).2, show strm (M.ws + M.ws) (b.sides / 2 ^ 16) r = fld (M.ws + M.ws) b.sides r by
    have := fld_strm (M.ws + M.ws) b.sides 0 r; rw [Nat.zero_add, Nat.mul_zero] at this; exact this.symm] at w
  rw [Nat.zero_add]
  have q := lanes_part (l := M.row) (a := M.coef) (b := fun V => scaled L (x.den (M.col V)) (x.look (M.col V))) r hb'
  rw [q] at w
  have pd : (0 : Rat) < (M.da : Rat) * L := Rat.mul_pos (Rat.natCast_pos.mpr pa) (Rat.natCast_pos.mpr pL)
  have pe : (0 : Rat) < ed := Rat.natCast_pos.mpr pe
  have ps : (0 : Rat) < M.ds := Rat.natCast_pos.mpr ps
  have act : ev (M.form (unpack M.wv b.entries) r) x.val =
      part (unpack M.wv b.entries) M.row (fun V => num (M.coef V) * num (scaled L (x.den (M.col V)) (x.look (M.col V)))) r / ((M.da : Rat) * L) := by
    rw [Model.ev_form]
    have : ∀ a c : Rat, a / c = 1 / c * a := fun a c => by grind
    rw [this (part _ _ _ _), ← part_mul]
    refine sumL_congr fun V hV => ?_
    have pa' : (0 : Rat) < M.da := Rat.natCast_pos.mpr pa
    have pL' : (0 : Rat) < L := Rat.natCast_pos.mpr pL
    have : num (scaled L (x.den (M.col V)) (x.look (M.col V))) = L * x.val (M.col V) := by
      by_cases n : x.look (M.col V) = 0
      · unfold Plan.val; rw [n, scaled_zero, num_zero]; grind
      · have := z V hV; rw [ite_eq_right n] at this
        exact scaled_num _ pL (badK_spec this).1
    simp only [this]
    split <;> grind
  rw [act]
  unfold WithinNum at w
  constructor
  · intro l hl
    obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
    refine scale_lo ps pe pd ?_
    have := w.1 l' hl'
    rw [show Nat.mul (Nat.mul M.da L) ed = M.da * L * ed from rfl, show Nat.mul M.ds ed = M.ds * ed from rfl,
      show Nat.mul (Nat.mul en M.ds) (Nat.mul M.da L) = en * M.ds * (M.da * L) from rfl] at this
    simpa only [cast_mul] using this
  · intro l hl
    obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
    refine scale_hi ps pe pd ?_
    have := w.2 l' hl'
    rw [show Nat.mul (Nat.mul M.da L) ed = M.da * L * ed from rfl, show Nat.mul M.ds ed = M.ds * ed from rfl,
      show Nat.mul (Nat.mul en M.ds) (Nat.mul M.da L) = en * M.ds * (M.da * L) from rfl] at this
    simpa only [cast_mul] using this

/-! ### Columns of a plan -/

/-- The records of consecutive columns with their numbers -/
def recL : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | j, s :: t => (j, s) :: recL (j + 1) t
theorem recL_append (j A B) : recL j (A ++ B) = recL j A ++ recL (j + A.length) B := by
  induction A generalizing j with
  | nil => rfl
  | cons s A ih => simp only [List.cons_append, recL, ih, List.length_cons, show j + 1 + A.length = j + (A.length + 1) by omega]
theorem allFrom_recL {P : Nat → Nat → Prop} {j t} : AllFrom P j t ↔ ∀ p ∈ recL j t, P p.1 p.2 := by
  induction t generalizing j with
  | nil => simp [AllFrom, recL]
  | cons s t ih => simp only [AllFrom, recL, List.mem_cons, forall_eq_or_imp, ih]
theorem costSum_recL (M : Model) (v : Nat → Rat) (j t) : M.costSum v j t = sumL (recL j t) fun p => num (M.cost p.2) * v p.1 := by
  induction t generalizing j with
  | nil => rfl
  | cons s t ih => simp only [Model.costSum, recL, sumL_cons, ih]
theorem recL_fields (j w N) : recL j (fields w N) = (List.range (cnt N)).map fun t => (j + t, fld w N t) := by
  unfold fields
  generalize cnt N = k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, recL_append, ih, List.map_append]; simp [recL]
theorem recL_length (j t) : (recL j t).length = t.length := by
  induction t generalizing j with
  | nil => rfl
  | cons s t ih => simp only [recL, List.length_cons, ih]
/-- The columns `j` to `j' - 1` lie within their bounds at the point `v`, and they cost `c`, in numerators of the costs. -/
def ColsOK (M : Model) (v : Nat → Rat) (j j' : Nat) (T : List Nat) (c : Rat) : Prop :=
  j' = j + (unpack M.wc T).length ∧ AllFrom (fun j s => (sideOf M.wb M.db s).Within 0 (v j)) j (unpack M.wc T) ∧
    M.costSum v j (unpack M.wc T) = c
theorem ColsOK.nil (M v j) : ColsOK M v j j [] 0 := ⟨rfl, trivial, rfl⟩
theorem ColsOK.append {M v j k l A B a b} (h1 : ColsOK M v j k A a) (h2 : ColsOK M v k l B b) : ColsOK M v j l (A ++ B) (a + b) := by
  obtain ⟨e1, p1, c1⟩ := h1
  obtain ⟨e2, p2, c2⟩ := h2
  refine ⟨by rw [unpack_append, List.length_append]; omega, ?_, ?_⟩
  · rw [unpack_append, allFrom_append, ← e1]; exact ⟨p1, p2⟩
  · rw [unpack_append, M.costSum_append, ← e1, c1, c2]

/-- 0 if `h` holds, else 1 -/
noncomputable def failK (h : Bool) : Nat := Bool.rec (nat_lit 1) (nat_lit 0) h
theorem failK_spec {h : Bool} (e : failK h = 0) : h = true := by cases h; exact absurd e (by decide); rfl
/-- The bounds in the record `r` of a column -/
noncomputable def boundsK (M : Model) (r : Nat) : Nat := Nat.mod r (Nat.pow (nat_lit 2) (Nat.add M.wb M.wb))
theorem boundsK_low (M : Model) (r : Nat) : low M.wb (boundsK M r) = low M.wb r ∧ low M.wb (boundsK M r / 2 ^ M.wb) = low M.wb (r / 2 ^ M.wb) := by
  show r % 2 ^ (M.wb + M.wb) % 2 ^ M.wb = _ ∧ r % 2 ^ (M.wb + M.wb) / 2 ^ M.wb % 2 ^ M.wb = _
  rw [Nat.pow_add, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.mod_mod]; exact ⟨rfl, rfl⟩
/-- 0 if the number 0 lies within the bounds of the record `r`, and 0 if `num n / d` does -/
noncomputable def zeroK (M : Model) (r : Nat) : Nat := gapB M.wb (nat_lit 1) (nat_lit 0) (boundsK M r) (nat_lit 0) (nat_lit 0)
noncomputable def valueK (M : Model) (d n r : Nat) : Nat :=
  Nat.add (failK (Nat.blt (nat_lit 0) d)) (gapB M.wb d (nat_lit 0) (boundsK M r) (posK n M.db) (negK n M.db))

theorem stay {j t B : Nat} (hB : 0 < B) (h : j % B + t < B) : (j + t) / B = j / B ∧ (j + t) % B = j % B + t := by
  have e : B * (j / B) + (j % B + t) = j + t := by rw [← Nat.add_assoc, Nat.div_add_mod]
  exact ⟨by rw [← e, Nat.mul_add_div hB, Nat.div_eq_of_lt h, Nat.add_zero], by rw [← e, Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
/-- The scaled value of a column that has a cost, and 0 for the others -/
noncomputable def paidVal (M : Model) (x : Plan) (L j r : Nat) : Nat := if M.cost r / 2 = 0 then 0 else scaled L (x.den j) (x.look j)
/-- The costs of consecutive columns in units of `1 / L`: positive ones in lane 0, negative ones in lane 1. Each chunk of columns lies in one segment
of the plan. -/
noncomputable def costSumK (M : Model) (x : Plan) (W G L B : Nat) (T : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => (nat_lit 0)) (fun N _ ih j => Nat.add
    (Seg.rec (motive := fun _ => Nat) (fun w d u => scan2 M.wc (Nat.pow (nat_lit 2) M.wc) w (Nat.pow (nat_lit 2) w)
        (fun r n => ifZ n (Nat.mul (zeroK M r) B) (Nat.add
          (ifZ (Nat.shiftRight (Nat.shiftRight r (Nat.add M.wb M.wb)) (nat_lit 1)) (nat_lit 0) (Nat.add
            (Nat.shiftLeft (Nat.mul (Nat.shiftRight (Nat.shiftRight r (Nat.add M.wb M.wb)) (nat_lit 1)) (Nat.mul (Nat.shiftRight n (nat_lit 1)) (Nat.div L d)))
              (Nat.mul W (Nat.mod (Nat.add (Nat.shiftRight r (Nat.add M.wb M.wb)) n) (nat_lit 2)))) (Nat.mul (badK L G w d) B)))
          (Nat.mul (valueK M d n r) B)))
        (cntK N) (body N j) (Nat.shiftRight u (Nat.add (nat_lit 16) (Nat.mul w (Nat.mod j (Nat.pow (nat_lit 2) x.b))))))
      (x.segK (Nat.shiftRight j x.b)))
    (ih (Nat.add j (cntK N)))) T
theorem costSumK_eq (M : Model) (x : Plan) (W G L B : Nat) (T : List Nat) : ∀ j,
    allC cntK (fun j N => Nat.ble (Nat.add (Nat.mod j (Nat.pow (nat_lit 2) x.b)) (cntK N)) (Nat.pow (nat_lit 2) x.b)) T j = true →
    costSumK M x W G L B T j = natL (recL j (unpack M.wc T)) fun p => mag (M.cost p.2) (paidVal M x L p.1 p.2) *
        2 ^ (W * (2 * 0 + sgn (M.cost p.2) (paidVal M x L p.1 p.2))) +
      (if x.look p.1 = 0 then zeroK M p.2 else (if M.cost p.2 / 2 = 0 then 0 else badK L G (x.seg (p.1 / 2 ^ x.b)).w (x.den p.1)) +
        valueK M (x.den p.1) (x.look p.1) p.2) * B := by
  induction T with
  | nil => intro j _; rfl
  | cons N T ih =>
    intro j h
    obtain ⟨a, b⟩ := sel_and (show sel (Nat.ble (j % 2 ^ x.b + cnt N) (2 ^ x.b)) (allC cntK _ T (j + cnt N)) false = true from h)
    have a := Nat.le_of_ble_eq_true a
    show _ + costSumK M x W G L B T (j + cnt N) = _
    rw [ih _ b, show unpack M.wc (N :: T) = fields M.wc N ++ unpack M.wc T from List.flatMap_cons, recL_append, natL_append, fields_length, recL_fields, natL_map]
    congr 1
    rw [x.segK_eq, shr_eq j]
    have two := Nat.two_pow_pos x.b
    have at_ : ∀ t, t < cnt N → (j + t) / 2 ^ x.b = j / 2 ^ x.b ∧ (j + t) % 2 ^ x.b = j % 2 ^ x.b + t := fun t ht =>
      stay two (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) a)
    have lk : ∀ t, t < cnt N → x.look (j + t) = fld (x.seg (j / 2 ^ x.b)).w (x.seg (j / 2 ^ x.b)).tab (j % 2 ^ x.b + t) ∧ x.den (j + t) = (x.seg (j / 2 ^ x.b)).den :=
      fun t ht => by unfold Plan.look Plan.den; rw [(at_ t ht).1, (at_ t ht).2]; exact ⟨rfl, rfl⟩
    rcases hs : x.seg (j / 2 ^ x.b) with ⟨w, d, u⟩
    rw [hs] at lk
    show scan2 M.wc (2 ^ M.wc) w (2 ^ w) _ (cnt N) (body N j) (Nat.shiftRight u (16 + w * (j % 2 ^ x.b))) = _
    rw [scan2_eq, body_eq, shr_eq u]
    refine natL_congr fun t ht => ?_
    obtain ⟨l1, l2⟩ := lk t (List.mem_range.mp ht)
    have l1 : x.look (j + t) = fld w u (j % 2 ^ x.b + t) := l1
    have l2 : x.den (j + t) = d := l2
    rw [← fld_strm, ← l1, show strm M.wc (N / 2 ^ 16) t = fld M.wc N t by have := fld_strm M.wc N 0 t; rw [Nat.zero_add, Nat.mul_zero] at this; exact this.symm]
    show _ = mag (M.cost (fld M.wc N t)) (paidVal M x L (j + t) (fld M.wc N t)) * _ + _
    rw [(at_ t (List.mem_range.mp ht)).1, hs, l2]
    generalize fld M.wc N t = r
    rw [ifZ_eq]
    unfold paidVal
    by_cases z : x.look (j + t) = 0
    · rw [ite_eq_left z, ite_eq_left z, z, scaled_zero, ite_self, mag_eq]; simp
    · rw [ite_eq_right z, ite_eq_right z, show Nat.shiftRight r (Nat.add M.wb M.wb) = M.cost r from shr_eq _ _,
        show Nat.shiftRight (M.cost r) 1 = M.cost r / 2 from shr_eq _ _, ifZ_eq]
      by_cases y : M.cost r / 2 = 0
      · rw [ite_eq_left y, ite_eq_left y, ite_eq_left y, mag_eq, y]
        show 0 + valueK _ _ _ _ * B = _
        simp only [Nat.zero_mul, Nat.zero_add]
      · rw [ite_eq_right y, ite_eq_right y, ite_eq_right y, l2, mag_scaled, sgn_scaled]
        show (M.cost r / 2 * (Nat.shiftRight (x.look (j + t)) 1 * (L / d))) <<< (W * ((M.cost r + x.look (j + t)) % 2)) + badK L G w d * B +
          valueK M d (x.look (j + t)) r * B = _
        rw [Nat.shiftLeft_eq, shr_eq, Nat.mul_zero, Nat.zero_add, Nat.add_assoc, ← Nat.add_mul]

/-- `p - q = num z` -/
noncomputable def isDiff (z p q : Nat) : Bool := signed z fun a b => Nat.beq (Nat.add p b) (Nat.add q a)
theorem isDiff_spec {z p q : Nat} (h : isDiff z p q = true) : (p : Rat) - q = num z := by
  obtain ⟨a, b, e, hk⟩ := signed_spec h
  have : ((p + b : Nat) : Rat) = (q + a : Nat) := congrArg _ (Nat.eq_of_beq_eq_true hk)
  simp only [cast_add] at this
  grind

/-- The test of the columns `j` to `j' - 1`. They cost `num z / L`. -/
noncomputable def colsTest (M : Model) (x : Plan) (W G L j j' : Nat) (T : List Nat) (z : Nat) : Bool :=
  sel (Nat.blt (nat_lit 0) (Nat.mul M.db L)) (sel (Nat.beq (Nat.add j (sumF cntK T)) j')
    (sel (allC cntK (fun j N => Nat.ble (Nat.add (Nat.mod j (Nat.pow (nat_lit 2) x.b)) (cntK N)) (Nat.pow (nat_lit 2) x.b)) T j)
      ((fun B => (fun S => sel (Nat.ble (Nat.mul (sumF cntK T) (Nat.pow (nat_lit 2) (Nat.add M.wc (Nat.succ G)))) (Nat.pow (nat_lit 2) W))
        (sel (Nat.blt S B) (isDiff z (lane W S (nat_lit 0)) (lane W S (nat_lit 1))) false) false)
        (costSumK M x W G L B T j)) (Nat.pow (nat_lit 2) (Nat.mul W (nat_lit 2)))) false) false) false

theorem pos2 {a b : Nat} (h : Nat.blt 0 (Nat.mul a b) = true) : 0 < a ∧ 0 < b := by
  have h : 0 < a * b := Nat.le_of_ble_eq_true h
  refine ⟨Nat.pos_of_ne_zero fun z => ?_, Nat.pos_of_ne_zero fun z => ?_⟩ <;> (rw [z] at h; simp at h)

theorem mem_recL {j w T} {p : Nat × Nat} (h : p ∈ recL j (unpack w T)) : p.2 < 2 ^ w := by
  have : ∀ {j t}, p ∈ recL j t → p.2 ∈ t := by
    intro j t
    induction t generalizing j with
    | nil => simp [recL]
    | cons s t ih =>
      intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
  obtain ⟨N, _, hN⟩ := List.mem_flatMap.mp (this h)
  obtain ⟨t, _, e⟩ := List.mem_map.mp hN
  rw [← e]; exact fld_lt _ _ _

theorem colsTest_spec {M : Model} {x : Plan} {W G L j j' z : Nat} {T : List Nat} (h : colsTest M x W G L j j' T z = true) :
    ColsOK M x.val j j' T (num z / (L : Rat)) := by
  obtain ⟨p, h⟩ := sel_and h
  obtain ⟨pb, pL⟩ := pos2 p
  obtain ⟨h0, h⟩ := sel_and h
  obtain ⟨al, h⟩ := sel_and h
  obtain ⟨h1, h⟩ := sel_and h
  obtain ⟨h2, h3⟩ := sel_and h
  have h0 : j + sumF cntK T = j' := Nat.eq_of_beq_eq_true h0
  have h1 : sumF cntK T * 2 ^ (M.wc + (G + 1)) ≤ 2 ^ W := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  rw [sumF_eq, show natL T cntK = (unpack M.wc T).length from (unpack_length _ _).symm] at h0 h1
  rw [costSumK_eq M x W G L _ T j al] at h2 h3
  obtain ⟨bad, e⟩ := natL_poison (fun p _ => rfl) h2
  rw [e] at h3
  have h3 := isDiff_spec h3
  have hb : natL (recL j (unpack M.wc T)) (fun p => mag (M.cost p.2) (paidVal M x L p.1 p.2)) < 2 ^ W := by
    refine natL_lt (B := 2 ^ (M.wc + (G + 1))) (fun p hp => mag_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (mem_recL hp)) ?_)
      (by rw [recL_length]; exact h1) (Nat.two_pow_pos _)
    unfold paidVal
    by_cases y : M.cost p.2 / 2 = 0
    · rw [ite_eq_left y]; exact Nat.two_pow_pos _
    rw [ite_eq_right y]
    by_cases n : x.look p.1 = 0
    · rw [n, scaled_zero]; exact Nat.two_pow_pos _
    · have := bad p hp; rw [ite_eq_right n, ite_eq_right y] at this
      exact (badK_spec (Nat.add_eq_zero_iff.mp this).1).2 _ (fld_lt _ _ _)
  have q := lanes_part (l := fun _ => 0) (a := fun p : Nat × Nat => M.cost p.2) (b := fun p => paidVal M x L p.1 p.2) 0 hb
  have q := q.symm.trans h3
  have pL' : (0 : Rat) < L := Rat.natCast_pos.mpr pL
  have pb' : (0 : Rat) < M.db := Rat.natCast_pos.mpr pb
  refine ⟨h0.symm, allFrom_recL.mpr fun p hp => ?_, ?_⟩
  · have b := bad p hp
    have one : (0 : Rat) < 1 := by decide
    have z0 : ((0 : Nat) : Rat) = 0 := rfl
    have o1 : ((1 : Nat) : Rat) = 1 := rfl
    by_cases n : x.look p.1 = 0
    · rw [ite_eq_left n] at b
      obtain ⟨w1, w2⟩ := gapB_spec b
      rw [(boundsK_low M p.2).1, z0, o1] at w1
      rw [(boundsK_low M p.2).2, z0, o1] at w2
      have v0 : x.val p.1 = 0 := by unfold Plan.val; rw [n, num_zero]; grind
      rw [v0]
      constructor
      · intro l hl
        obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
        have := scale_lo (l := l') (v := 0) (e := 0) pb' one one (by
          have := Rat.mul_le_mul_of_nonneg_right (show l' ≤ 0 by have := w1 l' hl'; grind) (show (0 : Rat) ≤ 1 by decide); grind)
        grind
      · intro l hl
        obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
        have := scale_hi (l := l') (v := 0) (e := 0) pb' one one (by have := w2 l' hl'; grind)
        grind
    · rw [ite_eq_right n] at b
      obtain ⟨b1, b2⟩ := Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp b).2
      have pd : (0 : Rat) < x.den p.1 := Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true (failK_spec b1))
      obtain ⟨w1, w2⟩ := gapB_spec b2
      rw [(boundsK_low M p.2).1, z0, posK_sub] at w1
      rw [(boundsK_low M p.2).2, z0, posK_sub] at w2
      constructor
      · intro l hl
        obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
        have := scale_lo (l := l') (v := num (x.look p.1)) (e := 0) pb' one pd (by have := w1 l' hl'; grind)
        unfold Plan.val; grind
      · intro l hl
        obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
        have := scale_hi (l := l') (v := num (x.look p.1)) (e := 0) pb' one pd (by have := w2 l' hl'; grind)
        unfold Plan.val; grind
  · rw [costSum_recL, ← q]
    have : ∀ a c : Rat, a / c = 1 / c * a := fun a c => by grind
    rw [this]
    unfold part
    rw [← sumL_mul]
    refine sumL_congr fun p hp => ?_
    rw [ite_eq_left (by rfl)]
    symm
    show 1 / (L : Rat) * (num (M.cost p.2) * num (paidVal M x L p.1 p.2)) = num (M.cost p.2) * x.val p.1
    unfold paidVal
    by_cases y : M.cost p.2 / 2 = 0
    · have z : num (M.cost p.2) = 0 := by unfold num; rw [y]; split <;> decide +kernel
      rw [z, Rat.zero_mul, Rat.zero_mul, Rat.mul_zero]
    rw [ite_eq_right y]
    have : num (scaled L (x.den p.1) (x.look p.1)) = L * x.val p.1 := by
      by_cases n : x.look p.1 = 0
      · unfold Plan.val; rw [n, scaled_zero, num_zero]; grind
      · have := bad p hp; rw [ite_eq_right n, ite_eq_right y] at this
        exact scaled_num _ pL (badK_spec (Nat.add_eq_zero_iff.mp this).1).1
    rw [this]; grind

/-! ### Rows of the prices -/

/-- A chunk of entries at the point `x`, each entry times the price of its row. The prices of its rows are the segment `q.2`. -/
noncomputable def paidBy (M : Model) (x : Nat → Rat) (q : Nat × Seg) : Rat :=
  sumL (fields M.wv q.1) fun V => num (M.coef V) * q.2.val (M.row V) * x (M.col V)

/-- What the priced rows of some blocks give. `T` lists their chunks of entries with the prices, for each group of rows. Every point `x` that
satisfies the rows with the widening `e` pays at least `v - e * n`. The chunks hold `c` entries. -/
def RowPiece (M : Model) (s r : Nat) (B : List RowBlock) (T : List (List (Nat × Seg))) (v n : Rat) (c : Nat) : Prop :=
  (∀ t ∈ T, t.length ≤ 2 ^ r ∧ ∀ q ∈ t, cnt q.1 ≤ 2 ^ s) ∧ natL T (fun t => natL t fun q => cnt q.1) = c ∧
  ∀ (e : Rat) (x : Nat → Rat), RowsOK M x e B → (M.da : Rat) * (v - e * n) ≤ sumL T fun t => sumL t (paidBy M x)
theorem RowPiece.nil (M s r) : RowPiece M s r [] [] 0 0 0 := ⟨by simp, rfl, fun e x _ => by show _ ≤ (0 : Rat); grind⟩
theorem RowPiece.append {M s r A B S T v w m n c d} (h1 : RowPiece M s r A S v m c) (h2 : RowPiece M s r B T w n d) :
    RowPiece M s r (A ++ B) (S ++ T) (v + w) (m + n) (c + d) := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  refine ⟨fun t ht => (List.mem_append.mp ht).elim (a1 t) (a2 t), by rw [natL_append, b1, b2], fun e x hx => ?_⟩
  have := c1 e x fun b hb => hx b (List.mem_append_left _ hb)
  have := c2 e x fun b hb => hx b (List.mem_append_right _ hb)
  rw [sumL_append]; grind

/-- The chunks of some blocks with the prices of their rows -/
def tableOf (P : List (RowBlock × Seg)) : List (Nat × Seg) := P.flatMap fun p => p.1.entries.map fun N => (N, p.2)
noncomputable def sameSeg (a b : Seg) : Bool := sel (Nat.beq a.w b.w) (sel (Nat.beq a.den b.den) (Nat.beq a.tab b.tab) false) false
theorem sameSeg_spec {a b : Seg} (h : sameSeg a b = true) : a = b := by
  obtain ⟨h1, h⟩ := sel_and h
  obtain ⟨h2, h3⟩ := sel_and h
  cases a; cases b
  rw [Seg.mk.injEq]; exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3⟩
noncomputable def sameTable (A : List (Nat × Seg)) : List (Nat × Seg) → Bool :=
  List.rec (fun B => List.rec true (fun _ _ _ => false) B)
    (fun a _ ih B => List.rec false (fun b B' _ => sel (Nat.beq a.1 b.1) (sel (sameSeg a.2 b.2) (ih B') false) false) B) A
theorem sameTable_spec {A} : ∀ {B}, sameTable A B = true → A = B := by
  induction A with
  | nil =>
    intro B h
    cases B with
    | nil => rfl
    | cons b B => exact absurd (show false = true from h) (by decide)
  | cons a A ih =>
    intro B h
    cases B with
    | nil => exact absurd (show false = true from h) (by decide)
    | cons b B =>
      obtain ⟨h1, h⟩ := sel_and (show sel (Nat.beq a.1 b.1) _ false = true from h)
      obtain ⟨h2, h⟩ := sel_and h
      rw [ih h, Prod.ext (Nat.eq_of_beq_eq_true h1) (sameSeg_spec h2)]

noncomputable def lenK {α : Type} (T : List α) : Nat := sumF (fun _ => nat_lit 1) T
theorem lenK_eq {α : Type} (T : List α) : lenK T = T.length := by
  rw [lenK, sumF_eq]
  induction T with
  | nil => rfl
  | cons V T ih => rw [natL_cons, ih, List.length_cons]; exact Nat.add_comm _ _

/-! A signed number `g` times the side that its sign selects: the lower one for a positive number. Lane 0 holds positive products, lane 1 negative
ones. `B` marks a side that does not exist. The factors belong to the sides `r` alone, so the kernel computes them once for equal sides. -/

/-- The factor for a positive number -/
noncomputable def encLo (w W B r : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (Nat.shiftRight (loF w r) (nat_lit 2)) (Nat.mul W (Nat.mod (Nat.shiftRight (loF w r) (nat_lit 1)) (nat_lit 2))))
    (Nat.mul (Nat.sub (nat_lit 1) (Nat.mod (loF w r) (nat_lit 2))) B)
/-- The factor for a negative number -/
noncomputable def encHi (w W B r : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (Nat.shiftRight (hiF w r) (nat_lit 2)) (Nat.mul W (Nat.sub (nat_lit 1) (Nat.mod (Nat.shiftRight (hiF w r) (nat_lit 1)) (nat_lit 2)))))
    (Nat.mul (Nat.sub (nat_lit 1) (Nat.mod (hiF w r) (nat_lit 2))) B)
theorem chosen_lt (w r g : Nat) : chosen w r g < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
theorem chosen_even {w r g : Nat} (h : g % 2 = 0) : chosen w r g = low w r := by show r >>> (w * (g % 2)) % 2 ^ w = _; rw [h]; rfl
theorem chosen_odd {w r g : Nat} (h : g % 2 = 1) : chosen w r g = low w (r / 2 ^ w) := by
  show r >>> (w * (g % 2)) % 2 ^ w = _; rw [h, Nat.mul_one, Nat.shiftRight_eq_div_pow]; rfl
theorem enc_eq (w W B r g : Nat) : g / 2 * (if g % 2 = 0 then encLo w W B r else encHi w W B r) =
    mag g (chosen w r g / 2) * 2 ^ (W * (2 * 0 + sgn g (chosen w r g / 2))) + g / 2 * (1 - chosen w r g % 2) * B := by
  have div4 : ∀ l : Nat, Nat.shiftRight l 2 = l / 2 / 2 := fun l => by rw [shr_eq]; omega
  rw [mag_eq, sgn_eq, Nat.mul_zero, Nat.zero_add]
  rcases Nat.mod_two_eq_zero_or_one g with h | h
  · rw [ite_eq_left h, chosen_even h]
    unfold encLo
    rw [loF_eq, div4, shr_eq, show (g + low w r / 2) % 2 = low w r / 2 % 2 by omega]
    show _ * ((low w r / 2 / 2) <<< (W * (low w r / 2 % 2)) + (1 - low w r % 2) * B) = _
    rw [Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  · rw [ite_eq_right (by omega), chosen_odd h]
    unfold encHi
    rw [hiF_eq, div4, shr_eq (low w (r / 2 ^ w)), show (g + low w (r / 2 ^ w) / 2) % 2 = 1 - low w (r / 2 ^ w) / 2 % 2 by omega]
    show _ * ((low w (r / 2 ^ w) / 2 / 2) <<< (W * (1 - low w (r / 2 ^ w) / 2 % 2)) + (1 - low w (r / 2 ^ w) % 2) * B) = _
    rw [Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]

/-- What a sum of such products says: no side is missing, and its two lanes hold the payments. -/
theorem pay_lanes {w W k gw : Nat} {s g : Nat → Nat} {f : Nat → Nat} (hg : ∀ t, t < k → g t < 2 ^ gw) (hW : k * 2 ^ (gw + w) ≤ 2 ^ W)
    (hf : ∀ t, t < k → f t = g t / 2 * (if g t % 2 = 0 then encLo w W (2 ^ (W * 2)) (s t) else encHi w W (2 ^ (W * 2)) (s t)))
    (h : natL (List.range k) f < 2 ^ (W * 2)) : payBad w s g k = 0 ∧
      ((lane W (natL (List.range k) f) 0 : Nat) : Rat) - (lane W (natL (List.range k) f) 1 : Nat) =
        sumL (List.range k) fun t => num (g t) * num (chosen w (s t) (g t) / 2) := by
  obtain ⟨z, e⟩ := natL_poison (fun t ht => (hf t (List.mem_range.mp ht)).trans (enc_eq _ _ _ _ _)) h
  constructor
  · rw [show payBad w s g k = _ from sumN_eq _ _]
    have : ∀ L : List Nat, (∀ V ∈ L, g V / 2 * (1 - chosen w (s V) (g V) % 2) = 0) → natL L (fun t => missing (chosen w (s t) (g t)) (g t)) = 0 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons V L ih =>
        rw [natL_cons, ih fun W hW => hL W (by simp [hW]), Nat.add_zero]
        show Nat.shiftRight (g V) 1 * (1 - chosen w (s V) (g V) % 2) = 0
        rw [shr_eq]; exact hL V (by simp)
    exact this _ z
  · rw [e]
    have hb : natL (List.range k) (fun t => mag (g t) (chosen w (s t) (g t) / 2)) < 2 ^ W := by
      refine natL_lt (B := 2 ^ (gw + w)) (fun t ht => mag_lt (hg t (List.mem_range.mp ht)) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (chosen_lt _ _ _)))
        (by rw [List.length_range]; exact hW) (Nat.two_pow_pos _)
    have := lanes_part (l := fun _ => 0) (a := g) (b := fun t => chosen w (s t) (g t) / 2) 0 hb
    exact this.trans (sumL_congr fun t _ => ite_eq_left rfl)
theorem pay_signed (w : Nat) (s g : Nat → Nat) (k : Nat) :
    ((payAll w s g k : Nat) : Rat) - 2 * (payNeg w s g k : Nat) = sumL (List.range k) fun t => num (g t) * num (chosen w (s t) (g t) / 2) := by
  have c1 : payAll w s g k = natL (List.range k) fun t => mag (g t) (chosen w (s t) (g t) / 2) := (sumN_eq _ _).trans (natL_congr fun t _ => by rw [shr_eq])
  have c2 : payNeg w s g k = natL (List.range k) fun t => mag (g t) (chosen w (s t) (g t) / 2) * sgn (g t) (chosen w (s t) (g t) / 2) :=
    (sumN_eq _ _).trans (natL_congr fun t _ => by rw [shr_eq]; rfl)
  rw [c1, c2, ← signed_sum]

/-- The width of a lane for the prices `y` of a block. A block has fewer than `2^16` rows. -/
noncomputable def rowW (M : Model) (y : Seg) : Nat := Nat.add (Nat.add y.w M.ws) (nat_lit 16)
/-- The prices of a block times the sides of its rows -/
noncomputable def rowPay (M : Model) (p : RowBlock × Seg) : Nat :=
  Seg.rec (motive := fun _ => Nat) (fun w _ u => (fun W => (fun B => scan2 (Nat.add M.ws M.ws) (Nat.pow (nat_lit 2) (Nat.add M.ws M.ws)) w (Nat.pow (nat_lit 2) w)
    (fun r g => ifZ g (nat_lit 0) (litF (fun r => Nat.mul (Nat.shiftRight g (nat_lit 1)) (ifZ (Nat.mod g (nat_lit 2)) (encLo M.ws W B r) (encHi M.ws W B r))) r))
    (cntK p.1.sides) (body p.1.sides (cntK p.1.sides)) (Nat.shiftRight u (nat_lit 16)))
    (Nat.pow (nat_lit 2) (Nat.mul W (nat_lit 2)))) (Nat.add (Nat.add w M.ws) (nat_lit 16))) p.2
noncomputable def normK (p : RowBlock × Seg) : Nat :=
  scan p.2.w (Nat.pow (nat_lit 2) p.2.w) (fun g => Nat.shiftRight g (nat_lit 1)) (cntK p.1.sides) (Nat.shiftRight p.2.tab (nat_lit 16))
theorem rowPay_eq (M : Model) (b : RowBlock) (y : Seg) : rowPay M (b, y) = natL (List.range (cnt b.sides)) fun t =>
    fld y.w y.tab t / 2 * (if fld y.w y.tab t % 2 = 0 then encLo M.ws (rowW M y) (2 ^ (rowW M y * 2)) (fld (M.ws + M.ws) b.sides t)
      else encHi M.ws (rowW M y) (2 ^ (rowW M y * 2)) (fld (M.ws + M.ws) b.sides t)) := by
  obtain ⟨w, d, u⟩ := y
  have e : rowPay M (b, ⟨w, d, u⟩) = scan2 (M.ws + M.ws) (2 ^ (M.ws + M.ws)) w (2 ^ w)
      (fun r g => ifZ g 0 (litF (fun r => Nat.shiftRight g 1 * ifZ (g % 2) (encLo M.ws (w + M.ws + 16) (2 ^ ((w + M.ws + 16) * 2)) r) (encHi M.ws (w + M.ws + 16) (2 ^ ((w + M.ws + 16) * 2)) r)) r))
      (cnt b.sides) (body b.sides (cnt b.sides)) (Nat.shiftRight u 16) := rfl
  rw [e]
  rw [scan2_eq, body_eq, shr_eq u]
  refine natL_congr fun t _ => ?_
  have f0 : ∀ w N, strm w (N / 2 ^ 16) t = fld w N t := fun w N => by have := fld_strm w N 0 t; rw [Nat.zero_add, Nat.mul_zero] at this; exact this.symm
  rw [f0, f0, litF_eq, ifZ_eq, ifZ_eq, shr_eq]
  show (if fld w u t = 0 then 0 else fld w u t / 2 * _) = fld w u t / 2 * _
  by_cases z : fld w u t = 0
  · rw [ite_eq_left z, z, Nat.zero_div, Nat.zero_mul]
  · rw [ite_eq_right z]; rfl
theorem normK_eq (b : RowBlock) (y : Seg) : normK (b, y) = rowNorm y.w (b, y.tab) := by
  have e : rowNorm y.w (b, y.tab) = natL (List.range (cnt b.sides)) fun t => Nat.shiftRight (fldK y.w y.tab t) 1 := sumN_eq _ _
  rw [e]
  show scan y.w (2 ^ y.w) _ (cnt b.sides) (Nat.shiftRight y.tab 16) = _
  rw [scan_eq, shr_eq y.tab]
  exact natL_congr fun t _ => by rw [fldK_eq]; have := fld_strm y.w y.tab 0 t; rw [Nat.zero_add, Nat.mul_zero] at this; rw [this]

/-- The test of a group of rows `B` with the prices `Y`, in units of `1 / L` -/
noncomputable def rowPrices (M : Model) (s r L : Nat) (B : List RowBlock) (Y : List Seg) (T : List (Nat × Seg)) (z n c : Nat) : Bool :=
  (fun P => sel (Nat.blt (nat_lit 0) (Nat.mul M.da L))
    (sel (allF (fun p => sel (Nat.beq (Nat.mod L p.2.den) (nat_lit 0)) (sel (Nat.blt (rowPay M p) (Nat.pow (nat_lit 2) (Nat.mul (rowW M p.2) (nat_lit 2))))
        (Nat.blt p.2.tab (Nat.pow (nat_lit 2) (Nat.add (nat_lit 16) (Nat.mul p.2.w (cntK p.1.sides))))) false) false) P)
      (sel (isDiff z (sumF (fun p => Nat.mul (Nat.div L p.2.den) (lane (rowW M p.2) (rowPay M p) (nat_lit 0))) P)
          (sumF (fun p => Nat.mul (Nat.div L p.2.den) (lane (rowW M p.2) (rowPay M p) (nat_lit 1))) P))
        (sel (Nat.beq (sumF (fun p => Nat.mul (Nat.div L p.2.den) (normK p)) P) n)
          (sel (sameTable (tableOf P) T)
            (sel (Nat.ble (lenK T) (Nat.pow (nat_lit 2) r))
              (sel (allF (fun q => Nat.ble (cntK q.1) (Nat.pow (nat_lit 2) s)) T) (Nat.beq (sumF (fun q => cntK q.1) T) c) false) false) false) false) false) false) false)
    (zipD Seg.zero B Y)

theorem paidBy_table (M : Model) (x : Nat → Rat) (b : RowBlock) (y : Seg) :
    sumL (b.entries.map fun N => (N, y)) (paidBy M x) = 1 / (y.den : Rat) * M.paid y.w x (b, y.tab) := by
  rw [sumL_map]
  unfold Model.paid unpack
  rw [sumL_flatMap, ← sumL_mul]
  refine sumL_congr fun N _ => ?_
  unfold paidBy
  rw [← sumL_mul]
  refine sumL_congr fun V _ => ?_
  unfold Model.priced Seg.val; grind

theorem rowPrices_spec {M : Model} {s r L z n c : Nat} {B : List RowBlock} {Y : List Seg} {T : List (Nat × Seg)}
    (h : rowPrices M s r L B Y T z n c = true) : RowPiece M s r B [T] (num z / ((M.ds : Rat) * L)) (n / (L : Rat)) c := by
  obtain ⟨p0, h⟩ := sel_and h
  obtain ⟨h1, h⟩ := sel_and h
  obtain ⟨h2, h⟩ := sel_and h
  obtain ⟨h3, h⟩ := sel_and h
  obtain ⟨h4, h⟩ := sel_and h
  obtain ⟨h5, h⟩ := sel_and h
  obtain ⟨h6, h7⟩ := sel_and h
  obtain ⟨pa, pL⟩ := pos2 p0
  have h1 := allF_spec h1
  have h2 := isDiff_spec h2
  have h3 : ((_ : Nat) : Rat) = n := congrArg _ (Nat.eq_of_beq_eq_true h3)
  have h4 := sameTable_spec h4
  have h5 := Nat.le_of_ble_eq_true h5
  have h7 := Nat.eq_of_beq_eq_true h7
  rw [lenK_eq] at h5
  rw [sumF_eq] at h7
  have h7 : natL T (fun q => cnt q.1) = c := h7
  refine ⟨fun t ht => ?_, by simpa using h7, fun e x hx => ?_⟩
  · rw [List.mem_singleton.mp ht]; exact ⟨h5, fun q hq => Nat.le_of_ble_eq_true (allF_spec h6 q hq)⟩
  · have pL' : (0 : Rat) < L := Rat.natCast_pos.mpr pL
    have pa' : (0 : Rat) < M.da := Rat.natCast_pos.mpr pa
    rw [sumL_cons, sumL_nil, ← h4, ← h2, ← h3, tableOf, sumL_flatMap, sumF_eq, sumF_eq, sumF_eq, natL_cast, natL_cast, natL_cast]
    have : ∀ A C N : Rat, (M.da : Rat) * ((A - C) / (M.ds * L) - e * (N / L)) =
        M.da / (M.ds * L) * A + (-1 * M.da / (M.ds * L) * C + -e * M.da / L * N) := fun A C N => by grind
    rw [this, ← sumL_mul, ← sumL_mul, ← sumL_mul, ← sumL_add, ← sumL_add]
    refine Rat.le_trans (sumL_le fun p hp => ?_) (show _ ≤ _ + (0 : Rat) by rw [Rat.add_zero]; exact Rat.le_refl)
    obtain ⟨a1, b⟩ := sel_and (h1 p hp)
    obtain ⟨a2, b⟩ := sel_and b
    have a1 : L % p.2.den = 0 := Nat.eq_of_beq_eq_true a1
    have hB : p.1 ∈ B := by rw [← zipD_fst Seg.zero B Y]; exact List.mem_map_of_mem hp
    obtain ⟨b1, y⟩ := p
    have a2 : rowPay M (b1, y) < 2 ^ (rowW M y * 2) := Nat.le_of_ble_eq_true a2
    have val := rowPay_eq M b1 y
    rw [val] at a2
    have small : cnt b1.sides ≤ 2 ^ 16 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
    obtain ⟨c1, c2⟩ := pay_lanes (w := M.ws) (gw := y.w) (s := fld (M.ws + M.ws) b1.sides) (g := fld y.w y.tab) (fun t _ => fld_lt _ _ _)
      (by show _ ≤ 2 ^ (y.w + M.ws + 16); rw [Nat.pow_add 2 (y.w + M.ws) 16, Nat.mul_comm]; exact Nat.mul_le_mul_left _ small) (fun _ _ => rfl) a2
    rw [← pay_signed, ← val] at c2
    have ek : ∀ w N, fldK w N = fld w N := fun w N => funext fun t => fldK_eq w N t
    have r1 : rowBad M y.w (b1, y.tab) = 0 := by unfold rowBad; rw [ek, ek]; exact c1
    have g := rowDual_block pa' (p := (b1, y.tab)) r1 (Nat.le_of_ble_eq_true b) (hx b1 hB)
    have pd : (0 : Rat) < y.den := Rat.natCast_pos.mpr (pos_of_dvd pL a1)
    have eL : (L : Rat) = y.den * (L / y.den : Nat) := by
      rw [← cast_mul]; exact congrArg _ (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero a1)).symm
    rw [paidBy_table]
    show M.da / (M.ds * L) * ((L / y.den * lane (rowW M y) (rowPay M (b1, y)) 0 : Nat) : Rat) + (-1 * M.da / (M.ds * L) *
      ((L / y.den * lane (rowW M y) (rowPay M (b1, y)) 1 : Nat) : Rat) + -e * M.da / L * ((L / y.den * normK (b1, y) : Nat) : Rat)) ≤ _
    have c2 : ((rowAll M y.w (b1, y.tab) : Nat) : Rat) - 2 * (rowNeg M y.w (b1, y.tab) : Nat) =
      (lane (rowW M y) (rowPay M (b1, y)) 0 : Nat) - (lane (rowW M y) (rowPay M (b1, y)) 1 : Nat) := by unfold rowAll rowNeg; rw [ek, ek]; exact c2.symm
    rw [c2] at g
    rw [cast_mul, cast_mul, cast_mul, normK_eq]
    generalize ((L / y.den : Nat) : Rat) = q at *
    have g := Rat.mul_le_mul_of_nonneg_left g (Rat.le_of_lt (show (0 : Rat) < 1 / y.den by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr pd))
    have pq : q / L = 1 / y.den := by rw [eL] at pL' ⊢; grind
    have e1 : ∀ A : Rat, M.da / (M.ds * L) * (q * A) = q / L * (M.da * (A / M.ds)) := fun A => by grind
    have e2 : ∀ A : Rat, -1 * M.da / (M.ds * L) * (q * A) = q / L * (M.da * (-1 * A / M.ds)) := fun A => by grind
    have e3 : ∀ A : Rat, -e * M.da / L * (q * A) = q / L * (M.da * (-(e * A))) := fun A => by grind
    rw [e1, e2, e3, pq]
    have le : ∀ a b c : Rat, a = b → b ≤ c → a ≤ c := fun a b c h => h ▸ id
    exact le _ _ _ (by grind) g

/-! ### Places of the entries -/

/-- `f a` for every element `a` of a list. The numbers of element `i` start at `i * n`. -/
def spread {α : Type} (n : Nat) (f : α → List Nat) : Nat → List α → List Nat
  | _, [] => []
  | i, a :: L => (f a).map (i * n + ·) ++ spread n f (i + 1) L
theorem spread_length {α : Type} (n f i) (L : List α) : (spread n f i L).length = natL L fun a => (f a).length := by
  induction L generalizing i with
  | nil => rfl
  | cons a L ih => simp only [spread, List.length_append, List.length_map, ih, natL_cons]
theorem mem_spread {α : Type} {n : Nat} {f : α → List Nat} {d : α} (hd : f d = []) {L : List α} : ∀ {i p : Nat}, i ≤ p / n →
    p % n ∈ f (L.getD (p / n - i) d) → p ∈ spread n f i L := by
  induction L with
  | nil => intro i p _ h; rw [List.getD_nil, hd] at h; cases h
  | cons a L ih =>
    intro i p hi h
    simp only [spread, List.mem_append, List.mem_map]
    by_cases z : p / n = i
    · left
      rw [z, Nat.sub_self] at h
      exact ⟨p % n, h, by rw [← z, Nat.mul_comm]; exact Nat.div_add_mod _ _⟩
    · right
      refine ih (by omega) ?_
      rw [show p / n - i = (p / n - (i + 1)) + 1 by omega] at h
      exact h
theorem sum_spread {α : Type} {n : Nat} {f : α → List Nat} {d : α} {F : Nat → Rat} {g : α → Nat → Rat} {T : List α} (hn : ∀ a ∈ T, ∀ q ∈ f a, q < n)
    (hF : ∀ p, p % n ∈ f (T.getD (p / n) d) → F p = g (T.getD (p / n) d) (p % n)) :
    ∀ (L : List α) (i : Nat), T.drop i = L → sumL (spread n f i L) F = sumL L fun a => sumL (f a) (g a) := by
  intro L
  induction L with
  | nil => intro i _; rfl
  | cons a L ih =>
    intro i h
    have ha : T.getD i d = a := by rw [List.getD_eq_getElem?_getD, ← List.head?_drop, h]; rfl
    have hm : a ∈ T := List.mem_of_mem_drop (h ▸ List.mem_cons_self)
    simp only [spread, sumL_append, sumL_cons]
    rw [ih (i + 1) (by rw [← List.tail_drop, h]; rfl), sumL_map]
    congr 1
    refine sumL_congr fun q hq => ?_
    have lt := hn a hm q hq
    have e1 : (i * n + q) / n = i := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt]; rfl
    have e2 : (i * n + q) % n = q := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
    have := hF (i * n + q) (by rw [e1, e2, ha]; exact hq)
    rwa [e1, e2, ha] at this

/-- Every chunk of entries with the prices of its rows: pieces, in a piece at most `2^u` groups, in a group at most `2^r` chunks, and in a
chunk at most `2^s` entries. A place is one number for the four of them, with `wp` bits. -/
structure Table where
  u : Nat
  r : Nat
  s : Nat
  wp : Nat
  tab : List (List (List (Nat × Seg)))
noncomputable def Table.pair (K : Table) (c : Nat) : Nat × Seg :=
  nth (nat_lit 0, Seg.zero) (nth [] (nth [] K.tab (c / 2 ^ (K.u + K.r))) (c / 2 ^ K.r % 2 ^ K.u)) (c % 2 ^ K.r)
/-- A chunk of entries, and the segment with the prices of its rows, in one structure -/
structure Part where
  N : Nat
  w : Nat
  d : Nat
  t : Nat
def Part.of (q : Nat × Seg) : Part := ⟨q.1, q.2.w, q.2.den, q.2.tab⟩
/-- The same for the kernel. It walks along each list only once. -/
noncomputable def Table.pairK (K : Table) (c : Nat) : Part :=
  Prod.rec (motive := fun _ => Part) (fun N y => Seg.rec (motive := fun _ => Part) (fun w d t => ⟨N, w, d, t⟩) y)
    (litF (fun a => litF (fun b => litF (fun i => nth (nat_lit 0, Seg.zero) (nth [] (nth [] K.tab a) b) i) (Nat.mod c (Nat.pow (nat_lit 2) K.r)))
      (Nat.mod (Nat.shiftRight c K.r) (Nat.pow (nat_lit 2) K.u))) (Nat.shiftRight c (Nat.add K.u K.r)))
theorem Table.pairK_eq (K : Table) (c : Nat) : K.pairK c = Part.of (K.pair c) := by
  unfold Table.pairK Table.pair
  rw [litF_eq, litF_eq, litF_eq, shr_eq, shr_eq, show K.u.add K.r = K.u + K.r from rfl,
    show Nat.mod (c / 2 ^ K.r) (Nat.pow (nat_lit 2) K.u) = c / 2 ^ K.r % 2 ^ K.u from rfl, show Nat.mod c (Nat.pow (nat_lit 2) K.r) = c % 2 ^ K.r from rfl]
  generalize nth (nat_lit 0, Seg.zero) (nth [] (nth [] K.tab (c / 2 ^ (K.u + K.r))) (c / 2 ^ K.r % 2 ^ K.u)) (c % 2 ^ K.r) = q
  rcases q with ⟨N, w, d, t⟩; rfl

/-- The entry at a place, the price of its row, and their product with the value of the column -/
noncomputable def Table.entry (M : Model) (K : Table) (p : Nat) : Nat := fld M.wv (K.pair (p / 2 ^ K.s)).1 (p % 2 ^ K.s)
noncomputable def Table.price (M : Model) (K : Table) (p : Nat) : Rat := (K.pair (p / 2 ^ K.s)).2.val (M.row (K.entry M p))
noncomputable def Table.term (M : Model) (K : Table) (x : Nat → Rat) (p : Nat) : Rat :=
  num (M.coef (K.entry M p)) * K.price M p * x (M.col (K.entry M p))
/-- The places that exist -/
def Table.Has (K : Table) (p : Nat) : Prop := p % 2 ^ K.s < cnt (K.pair (p / 2 ^ K.s)).1
def places1 (q : Nat × Seg) : List Nat := List.range (cnt q.1)
def places2 (s : Nat) (T : List (Nat × Seg)) : List Nat := spread (2 ^ s) places1 0 T
def places3 (s r : Nat) (T : List (List (Nat × Seg))) : List Nat := spread (2 ^ (s + r)) (places2 s) 0 T
def Table.places (K : Table) : List Nat := spread (2 ^ (K.s + K.r + K.u)) (places3 K.s K.r) 0 K.tab

/-- The parts of a place -/
theorem Table.pair_eq (K : Table) (p : Nat) : K.pair (p / 2 ^ K.s) =
    ((((K.tab.getD (p / 2 ^ (K.s + K.r + K.u)) []).getD (p % 2 ^ (K.s + K.r + K.u) / 2 ^ (K.s + K.r)) [])).getD
      (p % 2 ^ (K.s + K.r + K.u) % 2 ^ (K.s + K.r) / 2 ^ K.s) (0, Seg.zero)) := by
  unfold Table.pair
  rw [nth_eq, nth_eq, nth_eq]
  have e1 : p / 2 ^ K.s / 2 ^ (K.u + K.r) = p / 2 ^ (K.s + K.r + K.u) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  have e2 : p / 2 ^ K.s / 2 ^ K.r % 2 ^ K.u = p % 2 ^ (K.s + K.r + K.u) / 2 ^ (K.s + K.r) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.pow_add 2 (K.s + K.r) K.u, Nat.mod_mul_right_div_self]
  have e3 : p / 2 ^ K.s % 2 ^ K.r = p % 2 ^ (K.s + K.r + K.u) % 2 ^ (K.s + K.r) / 2 ^ K.s := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.pow_add 2 K.s K.r, Nat.mod_mul_right_div_self]
  rw [e1, e2, e3]
theorem Table.mod_eq (K : Table) (p : Nat) : p % 2 ^ K.s = p % 2 ^ (K.s + K.r + K.u) % 2 ^ (K.s + K.r) % 2 ^ K.s := by
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

theorem places2_lt {s r : Nat} {T : List (Nat × Seg)} (h : T.length ≤ 2 ^ r) (hs : ∀ q ∈ T, cnt q.1 ≤ 2 ^ s) : ∀ p ∈ places2 s T, p < 2 ^ (s + r) := by
  have key : ∀ (T : List (Nat × Seg)) (i : Nat), i + T.length ≤ 2 ^ r → (∀ q ∈ T, cnt q.1 ≤ 2 ^ s) → ∀ p ∈ spread (2 ^ s) places1 i T, p < 2 ^ (s + r) := by
    intro T
    induction T with
    | nil => intro i _ _ p hp; cases hp
    | cons q T ih =>
      intro i hi hs p hp
      simp only [List.length_cons] at hi
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
        have ht := List.mem_range.mp ht
        have := hs q (by simp)
        have : (i + 1) * 2 ^ s ≤ 2 ^ r * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.pow_add, Nat.mul_comm (2 ^ s)]
        rw [Nat.succ_mul] at this
        show i * 2 ^ s + t < _; omega
      · exact ih (i + 1) (by omega) (fun q hq => hs q (by simp [hq])) p hp
  exact key T 0 (by omega) hs
theorem places3_lt {s r u : Nat} {T : List (List (Nat × Seg))} (h : T.length ≤ 2 ^ u) (hr : ∀ t ∈ T, t.length ≤ 2 ^ r ∧ ∀ q ∈ t, cnt q.1 ≤ 2 ^ s) :
    ∀ p ∈ places3 s r T, p < 2 ^ (s + r + u) := by
  have key : ∀ (T : List (List (Nat × Seg))) (i : Nat), i + T.length ≤ 2 ^ u → (∀ t ∈ T, t.length ≤ 2 ^ r ∧ ∀ q ∈ t, cnt q.1 ≤ 2 ^ s) →
      ∀ p ∈ spread (2 ^ (s + r)) (places2 s) i T, p < 2 ^ (s + r + u) := by
    intro T
    induction T with
    | nil => intro i _ _ p hp; cases hp
    | cons t T ih =>
      intro i hi hs p hp
      simp only [List.length_cons] at hi
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hq := places2_lt (hs t (by simp)).1 (hs t (by simp)).2 q hq
        have : (i + 1) * 2 ^ (s + r) ≤ 2 ^ u * 2 ^ (s + r) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.pow_add 2 (s + r) u, Nat.mul_comm (2 ^ (s + r))]
        rw [Nat.succ_mul] at this
        show i * 2 ^ (s + r) + q < _; omega
      · exact ih (i + 1) (by omega) (fun q hq => hs q (by simp [hq])) p hp
  exact key T 0 (by omega) hr

theorem Table.mem_places {K : Table} {p : Nat} (h : K.Has p) : p ∈ K.places := by
  unfold Table.Has at h
  rw [K.pair_eq, K.mod_eq] at h
  have r1 : places1 (0, Seg.zero) = [] := rfl
  refine mem_spread (d := []) rfl (Nat.zero_le _) ?_
  rw [Nat.sub_zero]
  refine mem_spread (d := []) rfl (Nat.zero_le _) ?_
  rw [Nat.sub_zero]
  refine mem_spread (d := (0, Seg.zero)) r1 (Nat.zero_le _) ?_
  rw [Nat.sub_zero]
  exact List.mem_range.mpr h

/-- A sum over all places is a sum over all entries. -/
theorem Table.sum_places (M : Model) (K : Table) (x : Nat → Rat) (hu : ∀ T ∈ K.tab, T.length ≤ 2 ^ K.u)
    (hr : ∀ T ∈ K.tab, ∀ t ∈ T, t.length ≤ 2 ^ K.r ∧ ∀ q ∈ t, cnt q.1 ≤ 2 ^ K.s) :
    sumL K.places (K.term M x) = sumL K.tab fun T => sumL T fun t => sumL t (paidBy M x) := by
  let g1 : Nat × Seg → Nat → Rat := fun q t => num (M.coef (fld M.wv q.1 t)) * q.2.val (M.row (fld M.wv q.1 t)) * x (M.col (fld M.wv q.1 t))
  let g2 : List (Nat × Seg) → Nat → Rat := fun T p => g1 (T.getD (p / 2 ^ K.s) (0, Seg.zero)) (p % 2 ^ K.s)
  let g3 : List (List (Nat × Seg)) → Nat → Rat := fun T p => g2 (T.getD (p / 2 ^ (K.s + K.r)) []) (p % 2 ^ (K.s + K.r))
  unfold Table.places
  rw [sum_spread (d := []) (g := g3) (T := K.tab) (fun T hT => places3_lt (hu T hT) (hr T hT)) ?_ K.tab 0 rfl]
  · refine sumL_congr fun T hT => ?_
    unfold places3
    rw [sum_spread (d := []) (g := g2) (T := T) (fun t ht => places2_lt (hr T hT t ht).1 (hr T hT t ht).2) (fun p _ => rfl) T 0 rfl]
    refine sumL_congr fun t ht => ?_
    unfold places2
    rw [sum_spread (f := places1) (d := (0, Seg.zero)) (g := g1) (T := t) (fun q hq p hp => Nat.lt_of_lt_of_le (List.mem_range.mp hp) ((hr T hT t ht).2 q hq)) (fun p _ => rfl) t 0 rfl]
    refine sumL_congr fun q _ => ?_
    unfold paidBy fields places1
    rw [sumL_map]
  · intro p _
    show K.term M x p = _
    unfold Table.term Table.price Table.entry
    rw [K.pair_eq, K.mod_eq]
theorem Table.places_length (K : Table) : K.places.length = natL K.tab fun T => natL T fun t => natL t fun q => cnt q.1 := by
  unfold Table.places
  rw [spread_length]
  refine natL_congr fun T _ => ?_
  unfold places3
  rw [spread_length]
  refine natL_congr fun t _ => ?_
  unfold places2
  rw [spread_length]
  exact natL_congr fun q _ => by unfold places1; rw [List.length_range]

/-! ### Columns of the prices -/

/-- Column and place in one number. It increases along the column order. -/
noncomputable def Table.key (M : Model) (K : Table) (p : Nat) : Nat := M.col (K.entry M p) * 2 ^ K.wp + p

/-- The columns `j` to `j' - 1` with their entries: at every point `x` within the bounds, the cost of these columns minus their priced entries is
at least `z`, in units of `1 / M.da`. The places `Q` of the entries are different, and there are `c` of them. -/
def ColPiece (M : Model) (K : Table) (j j' : Nat) (T : List Nat) (z : Rat) (c : Nat) : Prop :=
  j' = j + (unpack M.wc T).length ∧ ∃ Q : List Nat, Asc (K.key M) (j' * 2 ^ K.wp) (j * 2 ^ K.wp) Q ∧ (∀ p ∈ Q, K.Has p) ∧ Q.length = c ∧
    ∀ x : Nat → Rat, AllFrom (fun j s => (sideOf M.wb M.db s).Within 0 (x j)) j (unpack M.wc T) →
      z ≤ (M.da : Rat) / M.dc * M.costSum x j (unpack M.wc T) - sumL Q (K.term M x)
theorem ColPiece.nil (M K j) : ColPiece M K j j [] 0 0 :=
  ⟨rfl, [], Nat.le_refl _, by simp, rfl, fun x _ => by show (0 : Rat) ≤ _ * (0 : Rat) - 0; grind⟩
theorem ColPiece.append {M K j k l A B a b c d} (h1 : ColPiece M K j k A a c) (h2 : ColPiece M K k l B b d) :
    ColPiece M K j l (A ++ B) (a + b) (c + d) := by
  obtain ⟨e1, Q1, p1, q1, l1, r1⟩ := h1
  obtain ⟨e2, Q2, p2, q2, l2, r2⟩ := h2
  refine ⟨by rw [unpack_append, List.length_append]; omega, Q1 ++ Q2, p1.append p2, fun p hp => (List.mem_append.mp hp).elim (q1 p) (q2 p),
    by rw [List.length_append, l1, l2], fun x hx => ?_⟩
  rw [unpack_append, allFrom_append, ← e1] at hx
  have := r1 x hx.1
  have := r2 x hx.2
  rw [unpack_append, M.costSum_append, sumL_append, ← e1]; grind

/-! The keys of a block are stored as steps: each key is the one before plus 1 plus a step. So they increase, and no test is needed. -/

/-- The keys from the steps `ds`, and one more than the last key -/
def climb : Nat → List Nat → List Nat
  | _, [] => []
  | lo, d :: t => (lo + d) :: climb (lo + d + 1) t
def top : Nat → List Nat → Nat
  | lo, [] => lo
  | lo, d :: t => top (lo + d + 1) t
theorem climb_append (lo A B) : climb lo (A ++ B) = climb lo A ++ climb (top lo A) B := by
  induction A generalizing lo with
  | nil => rfl
  | cons d A ih => simp only [List.cons_append, climb, top, ih]
theorem top_append (lo A B) : top lo (A ++ B) = top (top lo A) B := by
  induction A generalizing lo with
  | nil => rfl
  | cons d A ih => simp only [List.cons_append, top, ih]
theorem climb_length (lo A) : (climb lo A).length = A.length := by
  induction A generalizing lo with
  | nil => rfl
  | cons d A ih => simp only [climb, List.length_cons, ih]
theorem asc_climb {key g : Nat → Nat} {off hi : Nat} {ds : List Nat} : ∀ {lo}, top lo ds ≤ hi → (∀ q ∈ climb lo ds, key (g q) = off + q) →
    Asc key (off + hi) (off + lo) ((climb lo ds).map g) := by
  induction ds with
  | nil => intro lo h _; exact Nat.add_le_add_left h off
  | cons d ds ih =>
    intro lo h k
    have e := k (lo + d) List.mem_cons_self
    refine ⟨by rw [e]; omega, ?_⟩
    rw [e, Nat.add_assoc]
    exact ih h fun q hq => k q (List.mem_cons_of_mem _ hq)

/-- `f` summed over the keys whose steps are the lowest `k` fields of `D`. `z` continues with the number after the last key.
`litF` turns each key into a literal. Without it a key is a term as long as its number in the chunk, and con-leche needs far more time. -/
noncomputable def climbK (w P : Nat) (f z : Nat → Nat) (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun lo _ => z lo) (fun _ ih lo D => litF (fun q => Nat.add (f q) (ih (Nat.succ q) (Nat.shiftRight D w))) (Nat.add lo (Nat.mod D P))) k
theorem climbK_eq (w : Nat) (f z : Nat → Nat) (k lo D : Nat) : climbK w (2 ^ w) f z k lo D =
    natL (climb lo ((List.range k).map (strm w D))) f + z (top lo ((List.range k).map (strm w D))) := by
  induction k generalizing lo D with
  | zero => show z lo = 0 + z lo; rw [Nat.zero_add]
  | succ k ih =>
    show litF (fun q => f q + climbK w (2 ^ w) f z k (q + 1) (Nat.shiftRight D w)) (lo + D % 2 ^ w) = _
    rw [litF_eq]
    show f (lo + D % 2 ^ w) + climbK w (2 ^ w) f z k (lo + D % 2 ^ w + 1) (Nat.shiftRight D w) = _
    rw [ih, shr_eq, List.range_succ_eq_map, List.map_cons, List.map_map, strm_zero,
      show strm w D ∘ Nat.succ = strm w (D / 2 ^ w) from funext fun t => strm_succ w D t]
    exact (Nat.add_assoc _ _ _).symm

/-- The price at a place: its numerator and its denominator -/
noncomputable def Table.look (M : Model) (K : Table) (p : Nat) : Nat :=
  fld (K.pair (p / 2 ^ K.s)).2.w (K.pair (p / 2 ^ K.s)).2.tab (M.row (K.entry M p))
noncomputable def Table.den (K : Table) (p : Nat) : Nat := (K.pair (p / 2 ^ K.s)).2.den
theorem Table.price_eq (M : Model) (K : Table) (p : Nat) : K.price M p = num (K.look M p) / (K.den p : Rat) := rfl

/-- The entries of some columns times the prices of their rows in units of `1 / L`, in lanes by the column and the sign. A key is the number of the
column in the block and a place. An entry in another column, a place that does not exist, or a last key above `hi` breaks a rule. -/
noncomputable def placeSum (M : Model) (K : Table) (D W G L B j hi : Nat) (Q : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun lo => Nat.mul (Nat.sub lo hi) B) (fun I _ ih lo => climbK D (Nat.pow (nat_lit 2) D) (fun q =>
    Part.rec (motive := fun _ => Nat) (fun N w d u => Nat.add
        (ifZ (Nat.mod (Nat.shiftRight u (Nat.add (nat_lit 16) (Nat.mul w (Nat.mod (Nat.shiftRight
            (Nat.mod (Nat.shiftRight N (Nat.add (nat_lit 16) (Nat.mul M.wv (Nat.mod (Nat.mod q (Nat.pow (nat_lit 2) K.wp)) (Nat.pow (nat_lit 2) K.s))))) (Nat.pow (nat_lit 2) M.wv)) M.wa) (Nat.pow (nat_lit 2) M.wi))))) (Nat.pow (nat_lit 2) w)) (nat_lit 0) (Nat.add
          (Nat.shiftLeft (Nat.mul (Nat.shiftRight (Nat.mod
              (Nat.mod (Nat.shiftRight N (Nat.add (nat_lit 16) (Nat.mul M.wv (Nat.mod (Nat.mod q (Nat.pow (nat_lit 2) K.wp)) (Nat.pow (nat_lit 2) K.s))))) (Nat.pow (nat_lit 2) M.wv))
              (Nat.pow (nat_lit 2) M.wa)) (nat_lit 1)) (Nat.mul (Nat.shiftRight
            (Nat.mod (Nat.shiftRight u (Nat.add (nat_lit 16) (Nat.mul w (Nat.mod (Nat.shiftRight
            (Nat.mod (Nat.shiftRight N (Nat.add (nat_lit 16) (Nat.mul M.wv (Nat.mod (Nat.mod q (Nat.pow (nat_lit 2) K.wp)) (Nat.pow (nat_lit 2) K.s))))) (Nat.pow (nat_lit 2) M.wv)) M.wa) (Nat.pow (nat_lit 2) M.wi))))) (Nat.pow (nat_lit 2) w)) (nat_lit 1)) (Nat.div L d)))
            (Nat.mul W (Nat.add (Nat.mul (nat_lit 2) (Nat.shiftRight q K.wp)) (Nat.mod (Nat.add (Nat.mod
              (Nat.mod (Nat.shiftRight N (Nat.add (nat_lit 16) (Nat.mul M.wv (Nat.mod (Nat.mod q (Nat.pow (nat_lit 2) K.wp)) (Nat.pow (nat_lit 2) K.s))))) (Nat.pow (nat_lit 2) M.wv))
              (Nat.pow (nat_lit 2) M.wa))
            (Nat.mod (Nat.shiftRight u (Nat.add (nat_lit 16) (Nat.mul w (Nat.mod (Nat.shiftRight
            (Nat.mod (Nat.shiftRight N (Nat.add (nat_lit 16) (Nat.mul M.wv (Nat.mod (Nat.mod q (Nat.pow (nat_lit 2) K.wp)) (Nat.pow (nat_lit 2) K.s))))) (Nat.pow (nat_lit 2) M.wv)) M.wa) (Nat.pow (nat_lit 2) M.wi))))) (Nat.pow (nat_lit 2) w))) (nat_lit 2)))))
          (Nat.mul (badK L G w d) B)))
        (Nat.mul (Nat.add (Nat.xor (Nat.shiftRight
              (Nat.mod (Nat.shiftRight N (Nat.add (nat_lit 16) (Nat.mul M.wv (Nat.mod (Nat.mod q (Nat.pow (nat_lit 2) K.wp)) (Nat.pow (nat_lit 2) K.s))))) (Nat.pow (nat_lit 2) M.wv))
              (Nat.add M.wa M.wi)) (Nat.add j (Nat.shiftRight q K.wp)))
          (Nat.sub (Nat.succ (Nat.mod (Nat.mod q (Nat.pow (nat_lit 2) K.wp)) (Nat.pow (nat_lit 2) K.s))) (cntK N))) B))
      (Nat.rec (motive := fun _ => Part) (K.pairK (nat_lit 0)) (fun c _ => K.pairK (Nat.succ c)) (Nat.shiftRight (Nat.mod q (Nat.pow (nat_lit 2) K.wp)) K.s))) ih (cntK I) lo (body I j)) Q
theorem placeSum_eq (M : Model) (K : Table) (D W G L B j hi : Nat) (Q : List Nat) (lo : Nat) : placeSum M K D W G L B j hi Q lo =
    natL (climb lo (unpack D Q)) (fun q => mag (M.coef (K.entry M (q % 2 ^ K.wp))) (scaled L (K.den (q % 2 ^ K.wp)) (K.look M (q % 2 ^ K.wp))) *
        2 ^ (W * (2 * (q / 2 ^ K.wp) + sgn (M.coef (K.entry M (q % 2 ^ K.wp))) (scaled L (K.den (q % 2 ^ K.wp)) (K.look M (q % 2 ^ K.wp))))) +
      ((if K.look M (q % 2 ^ K.wp) = 0 then 0 else badK L G (K.pair (q % 2 ^ K.wp / 2 ^ K.s)).2.w (K.den (q % 2 ^ K.wp))) +
        ((M.col (K.entry M (q % 2 ^ K.wp)) ^^^ (j + q / 2 ^ K.wp)) + (q % 2 ^ K.wp % 2 ^ K.s + 1 - cnt (K.pair (q % 2 ^ K.wp / 2 ^ K.s)).1))) * B) +
      (top lo (unpack D Q) - hi) * B := by
  induction Q generalizing lo with
  | nil => show (lo - hi) * B = 0 + (lo - hi) * B; rw [Nat.zero_add]
  | cons I Q ih =>
    unfold placeSum
    dsimp only
    refine (climbK_eq D _ (placeSum M K D W G L B j hi Q) (cnt I) lo (body I j)).trans ?_
    rw [body_eq, ih, show unpack D (I :: Q) = fields D I ++ unpack D Q from List.flatMap_cons, climb_append, top_append, natL_append, fields_strm]
    refine (congrArg (· + _) (natL_congr fun q _ => ?_)).trans (Nat.add_assoc _ _ _).symm
    have lit : ∀ c, (Nat.rec (motive := fun _ => Part) (K.pairK (nat_lit 0)) (fun c _ => K.pairK (Nat.succ c)) c : Part) = Part.of (K.pair c) := fun c => by
      cases c <;> exact K.pairK_eq _
    rw [lit, show Nat.shiftRight (Nat.mod q (Nat.pow (nat_lit 2) K.wp)) K.s = q % 2 ^ K.wp / 2 ^ K.s from shr_eq _ _]
    generalize hp : q % 2 ^ K.wp = p
    have eq : Nat.shiftRight q K.wp = q / 2 ^ K.wp := shr_eq _ _
    rcases hs : K.pair (p / 2 ^ K.s) with ⟨N, w, d, u⟩
    have e0 : K.entry M p = fld M.wv N (p % 2 ^ K.s) := by unfold Table.entry; rw [hs]
    have e1 : K.look M p = fld w u (M.row (K.entry M p)) := by unfold Table.look; rw [hs]
    have e2 : K.den p = d := by unfold Table.den; rw [hs]
    have f : ∀ w N t, Nat.shiftRight N (16 + w * t) % 2 ^ w = fld w N t := fun w N t => by rw [shr_eq]; rfl
    show ifZ (Nat.shiftRight u (16 + w * (Nat.shiftRight (Nat.shiftRight N (16 + M.wv * (q % 2 ^ K.wp % 2 ^ K.s)) % 2 ^ M.wv) M.wa % 2 ^ M.wi)) % 2 ^ w) 0
      ((Nat.shiftRight (Nat.shiftRight N (16 + M.wv * (q % 2 ^ K.wp % 2 ^ K.s)) % 2 ^ M.wv % 2 ^ M.wa) 1 *
        (Nat.shiftRight (Nat.shiftRight u (16 + w * (Nat.shiftRight (Nat.shiftRight N (16 + M.wv * (q % 2 ^ K.wp % 2 ^ K.s)) % 2 ^ M.wv) M.wa % 2 ^ M.wi)) % 2 ^ w) 1 * (L / d))) <<<
        (W * (2 * Nat.shiftRight q K.wp + (Nat.shiftRight N (16 + M.wv * (q % 2 ^ K.wp % 2 ^ K.s)) % 2 ^ M.wv % 2 ^ M.wa +
          Nat.shiftRight u (16 + w * (Nat.shiftRight (Nat.shiftRight N (16 + M.wv * (q % 2 ^ K.wp % 2 ^ K.s)) % 2 ^ M.wv) M.wa % 2 ^ M.wi)) % 2 ^ w) % 2)) + badK L G w d * B) +
      ((Nat.shiftRight (Nat.shiftRight N (16 + M.wv * (q % 2 ^ K.wp % 2 ^ K.s)) % 2 ^ M.wv) (M.wa + M.wi) ^^^ (j + Nat.shiftRight q K.wp)) + (q % 2 ^ K.wp % 2 ^ K.s + 1 - cnt N)) * B = _
    rw [hp, eq, f M.wv, ← e0, show Nat.shiftRight (K.entry M p) M.wa % 2 ^ M.wi = M.row (K.entry M p) by rw [shr_eq]; rfl, f w, ← e1,
      show Nat.shiftRight (K.entry M p) (M.wa + M.wi) = M.col (K.entry M p) from shr_eq _ _, e2, ifZ_eq, Nat.add_mul (if K.look M p = 0 then 0 else _), ← Nat.add_assoc]
    congr 1
    by_cases z : K.look M p = 0
    · rw [ite_eq_left z, ite_eq_left z, z, scaled_zero, mag_eq]; simp
    · rw [ite_eq_right z, ite_eq_right z, mag_scaled, sgn_scaled, Nat.shiftLeft_eq, shr_eq, shr_eq]; rfl

/-- Bits of a lane for the payments of a block whose priced entries have lanes of `W` bits. A block has fewer than `2^16` columns. -/
noncomputable def payW (M : Model) (W : Nat) : Nat := Nat.add (Nat.add (Nat.add W (nat_lit 2)) M.wb) (nat_lit 16)
/-- The reduced costs of a block of columns at the bounds that their signs select. `S` holds the priced entries. A reduced cost is the cost times `k`
minus the priced entries. The factors that belong to the record of a column are computed once for equal records. -/
noncomputable def colPay (M : Model) (W k S C : Nat) : Nat :=
  (fun W' => (fun B => scan2 M.wc (Nat.pow (nat_lit 2) M.wc) (Nat.add W W) (Nat.pow (nat_lit 2) (Nat.add W W)) (fun r s => litF (fun r => (fun a b =>
      Nat.add (Nat.mul (Nat.sub a b) (encLo M.wb W' B r)) (Nat.mul (Nat.sub b a) (encHi M.wb W' B r)))
    (Nat.add (posK (Nat.shiftRight r (Nat.add M.wb M.wb)) k) (Nat.shiftRight s W)) (Nat.add (negK (Nat.shiftRight r (Nat.add M.wb M.wb)) k) (Nat.mod s (Nat.pow (nat_lit 2) W)))) r)
    (cntK C) (body C S) S) (Nat.pow (nat_lit 2) (Nat.mul W' (nat_lit 2)))) (payW M W)
/-- The reduced cost of column `t` of the block as a signed number -/
noncomputable def redOf' (M : Model) (W k S C t : Nat) : Nat :=
  net (posK (M.cost (fld M.wc C t)) k + lane W S (2 * t + 1)) (negK (M.cost (fld M.wc C t)) k + lane W S (2 * t))
theorem colPay_eq (M : Model) (W k S C : Nat) : colPay M W k S C = natL (List.range (cnt C)) fun t => redOf' M W k S C t / 2 *
    (if redOf' M W k S C t % 2 = 0 then encLo M.wb (payW M W) (2 ^ (payW M W * 2)) (fld M.wc C t) else encHi M.wb (payW M W) (2 ^ (payW M W * 2)) (fld M.wc C t)) := by
  unfold colPay
  refine (scan2_eq M.wc (W + W) _ (cnt C) (body C S) S).trans (natL_congr fun t _ => ?_)
  have f0 : strm M.wc (body C S) t = fld M.wc C t := by have := fld_strm M.wc C 0 t; rw [Nat.zero_add, Nat.mul_zero] at this; rw [body_eq]; exact this.symm
  rw [litF_eq, f0]
  show (posK (Nat.shiftRight (fld M.wc C t) (M.wb + M.wb)) k + Nat.shiftRight (strm (W + W) S t) W - (negK (Nat.shiftRight (fld M.wc C t) (M.wb + M.wb)) k + strm (W + W) S t % 2 ^ W)) *
      encLo M.wb (payW M W) (2 ^ (payW M W * 2)) (fld M.wc C t) + (negK (Nat.shiftRight (fld M.wc C t) (M.wb + M.wb)) k + strm (W + W) S t % 2 ^ W -
      (posK (Nat.shiftRight (fld M.wc C t) (M.wb + M.wb)) k + Nat.shiftRight (strm (W + W) S t) W)) * encHi M.wb (payW M W) (2 ^ (payW M W * 2)) (fld M.wc C t) = _
  rw [shr_eq (strm _ _ _), (strm_pair W S t).1, (strm_pair W S t).2, show Nat.shiftRight (fld M.wc C t) (M.wb + M.wb) = M.cost (fld M.wc C t) from shr_eq _ _]
  unfold redOf'
  generalize posK (M.cost (fld M.wc C t)) k + lane W S (2 * t + 1) = a
  generalize negK (M.cost (fld M.wc C t)) k + lane W S (2 * t) = b
  unfold net
  cases h : Nat.ble b a
  · have h : a < b := Nat.lt_of_not_le fun q => by rw [Nat.ble_eq_true_of_le q] at h; cases h
    show _ = (2 * (b - a) + 1) / 2 * (if (2 * (b - a) + 1) % 2 = 0 then _ else _)
    rw [ite_eq_right (by omega), show (2 * (b - a) + 1) / 2 = b - a by omega, Nat.sub_eq_zero_of_le (Nat.le_of_lt h), Nat.zero_mul, Nat.zero_add]
  · have h := Nat.le_of_ble_eq_true h
    show _ = 2 * (a - b) / 2 * (if 2 * (a - b) % 2 = 0 then _ else _)
    rw [ite_eq_left (by omega), show 2 * (a - b) / 2 = a - b by omega, Nat.sub_eq_zero_of_le h, Nat.zero_mul, Nat.add_zero]

/-- The sizes of the test of a block of columns: `L`, `G` and `W` for the priced entries, the bits `D` of a step, and `k = L * M.da / M.dc`. -/
structure ColSize where
  L : Nat
  G : Nat
  W : Nat
  D : Nat
  k : Nat
/-- The priced entries of a block of columns from column `j` on. `p` holds the records of the columns and the steps of the keys. -/
noncomputable def blockSum (M : Model) (K : Table) (j : Nat) (p : (Nat × List Nat) × ColSize) : Nat :=
  placeSum M K p.2.D p.2.W p.2.G p.2.L (Nat.pow (nat_lit 2) (Nat.mul p.2.W (Nat.mul (nat_lit 2) (cntK p.1.1)))) j (Nat.mul (cntK p.1.1) (Nat.pow (nat_lit 2) K.wp)) p.1.2 (nat_lit 0)
noncomputable def blockPay (M : Model) (K : Table) (j : Nat) (p : (Nat × List Nat) × ColSize) : Nat := colPay M p.2.W p.2.k (blockSum M K j p) p.1.1
noncomputable def blockOK (M : Model) (K : Table) (j : Nat) (p : (Nat × List Nat) × ColSize) : Bool :=
  sel (Nat.blt (nat_lit 0) p.2.L) (sel (Nat.beq (Nat.mul M.dc p.2.k) (Nat.mul p.2.L M.da))
    (sel (Nat.ble (Nat.mul (sumF cntK p.1.2) (Nat.pow (nat_lit 2) (Nat.add M.wa (Nat.succ p.2.G)))) (Nat.pow (nat_lit 2) p.2.W))
      (sel (Nat.ble (Nat.mul (Nat.pow (nat_lit 2) M.wc) p.2.k) (Nat.pow (nat_lit 2) p.2.W))
        (sel (Nat.blt (blockSum M K j p) (Nat.pow (nat_lit 2) (Nat.mul p.2.W (Nat.mul (nat_lit 2) (cntK p.1.1)))))
          (Nat.blt (blockPay M K j p) (Nat.pow (nat_lit 2) (Nat.mul (payW M p.2.W) (nat_lit 2)))) false) false) false) false) false
/-- The payments of a block in units of `1 / M.db` -/
noncomputable def blockVal (M : Model) (K : Table) (j : Nat) (p : (Nat × List Nat) × ColSize) : Rat :=
  ((lane (payW M p.2.W) (blockPay M K j p) (nat_lit 0) : Nat) - (lane (payW M p.2.W) (blockPay M K j p) (nat_lit 1) : Nat)) / (p.2.L : Rat)

theorem xor_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  have : a ^^^ b ^^^ b = 0 ^^^ b := by rw [h]
  rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
theorem blockOK_spec {M : Model} {K : Table} {j : Nat} {p : (Nat × List Nat) × ColSize} (pc : 0 < M.dc) (pb : 0 < M.db) (h : blockOK M K j p = true) :
    ColPiece M K j (j + cnt p.1.1) [p.1.1] (blockVal M K j p / (M.db : Rat)) (natL p.1.2 cnt) := by
  obtain ⟨⟨C, I⟩, ⟨L, G, W, D, k⟩⟩ := p
  obtain ⟨pL, h⟩ := sel_and h
  obtain ⟨hk, h⟩ := sel_and h
  obtain ⟨h1, h⟩ := sel_and h
  obtain ⟨h4, h⟩ := sel_and h
  obtain ⟨h2, h5⟩ := sel_and h
  have pL : 0 < L := Nat.le_of_ble_eq_true pL
  have hk : M.dc * k = L * M.da := Nat.eq_of_beq_eq_true hk
  have h1 : sumF cntK I * 2 ^ (M.wa + (G + 1)) ≤ 2 ^ W := Nat.le_of_ble_eq_true h1
  have h4 : 2 ^ M.wc * k ≤ 2 ^ W := Nat.le_of_ble_eq_true h4
  have h2 : placeSum M K D W G L (2 ^ (W * (2 * cnt C))) j (cnt C * 2 ^ K.wp) I 0 < 2 ^ (W * (2 * cnt C)) := Nat.le_of_ble_eq_true h2
  have h5 : colPay M W k (placeSum M K D W G L (2 ^ (W * (2 * cnt C))) j (cnt C * 2 ^ K.wp) I 0) C < 2 ^ (payW M W * 2) := Nat.le_of_ble_eq_true h5
  show ColPiece M K j (j + cnt C) [C] (((lane (payW M W) (colPay M W k (placeSum M K D W G L (2 ^ (W * (2 * cnt C))) j (cnt C * 2 ^ K.wp) I 0) C) 0 : Nat) -
    (lane (payW M W) (colPay M W k (placeSum M K D W G L (2 ^ (W * (2 * cnt C))) j (cnt C * 2 ^ K.wp) I 0) C) 1 : Nat)) / (L : Rat) / (M.db : Rat)) (natL I cnt)
  rw [sumF_eq, show natL I cntK = ((climb 0 (unpack D I)).map (· % 2 ^ K.wp)).length by rw [List.length_map, climb_length, unpack_length]; rfl] at h1
  generalize hB : 2 ^ (W * (2 * cnt C)) = B at h2 h5 ⊢
  -- no key breaks a rule
  have eS := placeSum_eq M K D W G L B j (cnt C * 2 ^ K.wp) I 0
  generalize placeSum M K D W G L B j (cnt C * 2 ^ K.wp) I 0 = S at h2 h5 eS ⊢
  have last : top 0 (unpack D I) - cnt C * 2 ^ K.wp = 0 := by
    rcases Nat.eq_zero_or_pos (top 0 (unpack D I) - cnt C * 2 ^ K.wp) with z | z
    · exact z
    · have := Nat.mul_le_mul_right B z; rw [Nat.succ_mul, Nat.zero_mul] at this; omega
  rw [last, Nat.zero_mul, Nat.add_zero] at eS
  rw [eS] at h2
  obtain ⟨bad, e⟩ := natL_poison (fun q _ => rfl) h2
  rw [e] at eS
  clear e h2
  have col : ∀ q ∈ climb 0 (unpack D I), M.col (K.entry M (q % 2 ^ K.wp)) = j + q / 2 ^ K.wp := fun q hq =>
    xor_zero (Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp (bad q hq)).2).1
  have asc : Asc (K.key M) ((j + cnt C) * 2 ^ K.wp) (j * 2 ^ K.wp) ((climb 0 (unpack D I)).map (· % 2 ^ K.wp)) := by
    have := asc_climb (key := K.key M) (g := (· % 2 ^ K.wp)) (off := j * 2 ^ K.wp) (hi := cnt C * 2 ^ K.wp) (ds := unpack D I) (lo := 0) (by omega) fun q hq => by
      show M.col (K.entry M (q % 2 ^ K.wp)) * 2 ^ K.wp + q % 2 ^ K.wp = _
      rw [col q hq, Nat.add_mul, Nat.add_assoc, Nat.mul_comm (q / 2 ^ K.wp), Nat.div_add_mod]
    rwa [← Nat.add_mul, Nat.add_zero] at this
  have has : ∀ p ∈ (climb 0 (unpack D I)).map (· % 2 ^ K.wp), K.Has p := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have := (Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp (bad q hq)).2).2
    exact Nat.le_of_sub_eq_zero this
  have bad' : ∀ p ∈ (climb 0 (unpack D I)).map (· % 2 ^ K.wp), (if K.look M p = 0 then 0 else badK L G (K.pair (p / 2 ^ K.s)).2.w (K.den p)) = 0 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (Nat.add_eq_zero_iff.mp (bad q hq)).1
  have eS : S = natL ((climb 0 (unpack D I)).map (· % 2 ^ K.wp)) fun p => mag (M.coef (K.entry M p)) (scaled L (K.den p) (K.look M p)) *
      2 ^ (W * (2 * (M.col (K.entry M p) - j) + sgn (M.coef (K.entry M p)) (scaled L (K.den p) (K.look M p)))) := by
    rw [eS, natL_map]
    exact natL_congr fun q hq => by rw [col q hq, Nat.add_sub_cancel_left]
  have small : ∀ p ∈ (climb 0 (unpack D I)).map (· % 2 ^ K.wp), p < 2 ^ K.wp := fun p hp => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have len : ((climb 0 (unpack D I)).map (· % 2 ^ K.wp)).length = natL I cnt := by rw [List.length_map, climb_length, unpack_length]
  generalize (climb 0 (unpack D I)).map (· % 2 ^ K.wp) = Q at *
  clear bad col last hB
  have hb' : natL Q (fun q => mag (M.coef (K.entry M q)) (scaled L (K.den q) (K.look M q))) < 2 ^ W := by
    refine natL_lt (B := 2 ^ (M.wa + (G + 1))) (fun q hq => mag_lt (M.coef_lt _) ?_) h1 (Nat.two_pow_pos _)
    by_cases n : K.look M q = 0
    · rw [n, scaled_zero]; exact Nat.two_pow_pos _
    · have := bad' q hq; rw [ite_eq_right n] at this
      exact (badK_spec this).2 _ (fld_lt _ _ _)
  have lan := fun t => lanes_part (l := fun q => M.col (K.entry M q) - j) (a := fun q => M.coef (K.entry M q))
    (b := fun q => scaled L (K.den q) (K.look M q)) t hb'
  rw [← eS] at lan
  clear eS
  have pL' : (0 : Rat) < L := Rat.natCast_pos.mpr pL
  have pc' : (0 : Rat) < M.dc := Rat.natCast_pos.mpr pc
  have pb' : (0 : Rat) < M.db := Rat.natCast_pos.mpr pb
  have hk' : (M.dc : Rat) * k = L * M.da := by rw [← cast_mul, ← cast_mul]; exact congrArg _ hk
  -- the payments
  have wide : ∀ t, t < cnt C → redOf' M W k S C t < 2 ^ (W + 2) := fun t _ => by
    have lt : ∀ i, lane W S i < 2 ^ W := fun i => Nat.mod_lt _ (Nat.two_pow_pos W)
    have c : M.cost (fld M.wc C t) ≤ 2 ^ M.wc := Nat.le_trans (Nat.div_le_self _ _) (Nat.le_of_lt (fld_lt _ _ _))
    have half : ∀ a, a ≤ 1 → M.cost (fld M.wc C t) / 2 * a * k ≤ 2 ^ W := fun a ha => Nat.le_trans (Nat.mul_le_mul_right k
      (Nat.le_trans (Nat.mul_le_mul_left _ ha) (by rw [Nat.mul_one]; exact Nat.le_trans (Nat.div_le_self _ _) c))) h4
    have p1 : posK (M.cost (fld M.wc C t)) k ≤ 2 ^ W := by unfold posK; rw [shr_eq]; exact half _ (Nat.sub_le _ _)
    have p2 : negK (M.cost (fld M.wc C t)) k ≤ 2 ^ W := by unfold negK; rw [shr_eq]; exact half _ (by show _ % 2 ≤ 1; omega)
    have l1 := lt (2 * t + 1)
    have l2 := lt (2 * t)
    rw [Nat.pow_add]
    unfold redOf'
    have ha : posK (M.cost (fld M.wc C t)) k + lane W S (2 * t + 1) < 2 * 2 ^ W := by omega
    have hb : negK (M.cost (fld M.wc C t)) k + lane W S (2 * t) < 2 * 2 ^ W := by omega
    generalize posK (M.cost (fld M.wc C t)) k + lane W S (2 * t + 1) = a at *
    generalize negK (M.cost (fld M.wc C t)) k + lane W S (2 * t) = b at *
    clear lan h1 h4 h5 hb' c half p1 p2 l1 l2
    unfold net
    cases Nat.ble b a
    · show 2 * (b - a) + 1 < _; omega
    · show 2 * (a - b) < _; omega
  rw [colPay_eq] at h5 ⊢
  have cntC : cnt C ≤ 2 ^ 16 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  obtain ⟨badp, val⟩ := pay_lanes (w := M.wb) (gw := W + 2) (s := fld M.wc C) (g := redOf' M W k S C) wide
    (by show _ ≤ 2 ^ (W + 2 + M.wb + 16); rw [Nat.pow_add 2 (W + 2 + M.wb) 16, Nat.mul_comm]; exact Nat.mul_le_mul_left _ cntC) (fun _ _ => rfl) h5
  rw [val]
  have cl : unpack M.wc [C] = fields M.wc C := by simp [unpack]
  refine ⟨by rw [cl, fields_length], Q, asc, has, len, fun x hx => ?_⟩
  rw [cl] at hx ⊢
  have hx := allFrom_fields.mp hx
  have rng : ∀ q ∈ Q, j ≤ M.col (K.entry M q) ∧ M.col (K.entry M q) < j + cnt C := by
    intro q hq
    have ⟨a, b⟩ := (asc.range).2 q hq
    have small := small q hq
    unfold Table.key at a b
    constructor
    · have : j * 2 ^ K.wp < (M.col (K.entry M q) + 1) * 2 ^ K.wp := by rw [Nat.succ_mul]; omega
      have := Nat.lt_of_mul_lt_mul_right this; omega
    · have : M.col (K.entry M q) * 2 ^ K.wp < (j + cnt C) * 2 ^ K.wp := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) b
      exact Nat.lt_of_mul_lt_mul_right this
  have red : ∀ t, num (redOf' M W k S C t) = k * num (M.cost (fld M.wc C t)) - part Q (fun q => M.col (K.entry M q) - j)
      (fun q => num (M.coef (K.entry M q)) * num (scaled L (K.den q) (K.look M q))) t := by
    intro t
    unfold redOf'
    rw [net_spec, ← lan, cast_add, cast_add]
    have := posK_sub (M.cost (fld M.wc C t)) k
    grind
  -- each payment is a lower bound for the reduced cost times `x`
  have low := pay_spec (d := M.db) (e := 0) (v := fun t => x (j + t)) badp fun t ht => hx t ht
  rw [pay_signed, show ∀ a c : Rat, a - 0 * c = a from fun a c => by grind] at low
  have key : sumL (List.range (cnt C)) (fun t => num (redOf' M W k S C t) * x (j + t)) =
      L * ((M.da : Rat) / M.dc * M.costSum x j (fields M.wc C) - sumL (Q) (K.term M x)) := by
    rw [M.costSum_fields, show ∀ a b : Rat, a - b = a + (-1) * b by grind, show ∀ a b c d : Rat, a * (b * c + (-1) * d) = (a * b) * c + (-a) * d by grind, ← sumL_mul]
    have s2 : sumL (Q) (K.term M x) = sumL (List.range (cnt C)) fun t =>
        part (Q) (fun q => M.col (K.entry M q) - j)
          (fun q => 1 / (L : Rat) * (num (M.coef (K.entry M q)) * num (scaled L (K.den q) (K.look M q)))) t * x (j + t) := by
      rw [← sumR_group _ (fun q => M.col (K.entry M q) - j) _ 0 (cnt C) (fun q hq => by have := rng q hq; omega), sumR_range]
      refine sumL_congr fun t _ => ?_
      unfold part
      rw [Nat.zero_add, show ∀ a b : Rat, a * b = b * a from fun a b => by grind, ← sumL_mul]
      refine sumL_congr fun q hq => ?_
      have := rng q hq
      split
      · rename_i e; have e : M.col (K.entry M q) - j = t := e
        have sc : num (scaled L (K.den q) (K.look M q)) = L * K.price M q := by
          by_cases n : K.look M q = 0
          · rw [K.price_eq, n, scaled_zero, num_zero]; grind
          · have := bad' q hq; rw [ite_eq_right n] at this
            rw [K.price_eq]; exact scaled_num _ pL (badK_spec this).1
        show num (M.coef (K.entry M q)) * K.price M q * x (M.col (K.entry M q)) =
          x (j + t) * (1 / (L : Rat) * (num (M.coef (K.entry M q)) * num (scaled L (K.den q) (K.look M q))))
        rw [sc, show M.col (K.entry M q) = j + t by omega]; grind
      · grind
    rw [s2, ← sumL_mul, ← sumL_add]
    refine sumL_congr fun t _ => ?_
    rw [red, part_mul]
    have : (k : Rat) = L * (M.da / M.dc) := by grind
    rw [this]; grind
  rw [key] at low
  have := Rat.mul_le_mul_of_nonneg_left low (Rat.le_of_lt (Rat.inv_pos.mpr pL'))
  have e1 : ∀ a : Rat, (L : Rat)⁻¹ * (a / M.db) = a / L / M.db := fun a => by grind
  have e2 : ∀ a : Rat, (L : Rat)⁻¹ * (L * a) = a := fun a => by grind
  rw [e1, e2] at this
  exact this

/-- `sumC` for rational numbers. It meets the same terms as `allC`, so the kernel finds the numbers of each block in its cache. -/
noncomputable def ratC {α : Type} (n : α → Nat) (g : Nat → α → Rat) (T : List α) : Nat → Rat :=
  List.rec (fun _ => 0) (fun N _ ih j => g j N + ih (Nat.add j (n N))) T

/-- The test of a group of columns. The reduced costs at the bounds sum to `z / M.db`. -/
noncomputable def colPrices (M : Model) (K : Table) (j j' : Nat) (C : List Nat) (O : List (List Nat)) (S : List ColSize) (z : Rat) (c : Nat) : Bool :=
  (fun P => sel (Nat.blt (nat_lit 0) (Nat.mul M.dc M.db)) (sel (Nat.beq (Nat.add j (sumF cntK C)) j')
      (sel (allC (fun p => cntK p.1.1) (blockOK M K) P j) (sel (decide (ratC (fun p => cntK p.1.1) (blockVal M K) P j = z))
        (Nat.beq (sumF (fun p => sumF cntK p.1.2) P) c) false) false) false) false)
    (zipD ⟨nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0⟩ (zipD [] C O) S)
theorem blocks_spec {M : Model} {K : Table} (pc : 0 < M.dc) (pb : 0 < M.db) {P : List ((Nat × List Nat) × ColSize)} : ∀ {j : Nat},
    allC (fun p => cntK p.1.1) (blockOK M K) P j = true → ColPiece M K j (j + sumF cntK (P.map fun p => p.1.1)) (P.map fun p => p.1.1)
      (ratC (fun p => cntK p.1.1) (blockVal M K) P j / (M.db : Rat)) (sumF (fun p => sumF cntK p.1.2) P) := by
  induction P with
  | nil =>
    intro j _
    refine cast ?_ (ColPiece.nil M K j)
    show ColPiece M K j j [] 0 0 = ColPiece M K j j [] ((0 : Rat) / _) 0
    congr 1; grind
  | cons p P ih =>
    intro j h
    obtain ⟨a, b⟩ := sel_and (show sel (blockOK M K j p) (allC (fun p => cntK p.1.1) (blockOK M K) P (j + cnt p.1.1)) false = true from h)
    refine cast ?_ ((blockOK_spec pc pb a).append (ih b))
    show ColPiece M K j (j + cnt p.1.1 + sumF cntK (P.map fun p => p.1.1)) (p.1.1 :: P.map fun p => p.1.1) _ _ =
      ColPiece M K j (j + (cnt p.1.1 + sumF cntK (P.map fun p => p.1.1))) (p.1.1 :: P.map fun p => p.1.1)
        ((blockVal M K j p + ratC (fun p => cntK p.1.1) (blockVal M K) P (j + cnt p.1.1)) / (M.db : Rat)) (sumF cntK p.1.2 + sumF (fun p => sumF cntK p.1.2) P)
    rw [Nat.add_assoc, sumF_eq (T := p.1.2)]
    congr 1
    grind
theorem colPrices_spec {M : Model} {K : Table} {j j' c : Nat} {z : Rat} {C : List Nat} {O : List (List Nat)} {S : List ColSize}
    (h : colPrices M K j j' C O S z c = true) : ColPiece M K j j' C (z / (M.db : Rat)) c := by
  obtain ⟨p0, h⟩ := sel_and h
  obtain ⟨h1, h⟩ := sel_and h
  obtain ⟨h2, h⟩ := sel_and h
  obtain ⟨h3, h4⟩ := sel_and h
  obtain ⟨pc, pb⟩ := pos2 p0
  have h1 : j + sumF cntK C = j' := Nat.eq_of_beq_eq_true h1
  have h4 := Nat.eq_of_beq_eq_true h4
  rw [← of_decide_eq_true h3, ← h4, ← h1]
  have fst : (zipD ⟨0, 0, 0, 0, 0⟩ (zipD [] C O) S).map (fun p => p.1.1) = C := by
    rw [show (fun p : (Nat × List Nat) × ColSize => p.1.1) = Prod.fst ∘ Prod.fst from rfl, ← List.map_map, zipD_fst, zipD_fst]
  have := blocks_spec pc pb h2
  rw [fst] at this
  exact this

/-! ### From the groups to the LP

   A certificate names what a group or a piece of groups claims. The claims of a piece are put together by one theorem for each pass. -/

theorem sumL_flatten {α : Type} (L : List (List α)) (f : α → Rat) : sumL L.flatten f = sumL L fun K => sumL K f := by
  induction L with
  | nil => rfl
  | cons K L ih => rw [List.flatten_cons, sumL_append, sumL_cons, ih]
theorem flatMap_pieces {α β : Type} (f : α → List β) (L : List (List α)) : (L.map fun K => K.flatMap f).flatten = L.flatten.flatMap f := by
  induction L with
  | nil => rfl
  | cons K L ih => rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.flatMap_append, ih]

theorem RowsOK.all {M v e} {B : List RowBlock} {L : List (List RowBlock)} (h : All (RowsOK M v e) L) (hB : L.flatten = B) : RowsOK M v e B := by
  subst hB
  induction L with
  | nil => intro b hb; cases hb
  | cons G L ih => rw [List.flatten_cons]; exact h.1.append (ih h.2)

/-- Each claim starts at the column where the one before ends. -/
noncomputable def linked {α : Type} (first last : α → Nat) (k : Nat) (L : List α) : Nat → Bool :=
  List.rec (fun j => Nat.beq j k) (fun q _ ih j => sel (Nat.beq (first q) j) (ih (last q)) false) L

/-- The plan in the columns `j` to `k - 1`: they cost `c`. -/
structure CostClaim where
  cols : List Nat
  j : Nat
  k : Nat
  c : Rat
def CostClaim.Holds (M : Model) (v : Nat → Rat) (q : CostClaim) : Prop := ColsOK M v q.j q.k q.cols q.c
theorem CostClaim.all {M v j k c} {C : List Nat} {L : List CostClaim} (h : All (CostClaim.Holds M v) L) (hl : linked CostClaim.j CostClaim.k k L j = true)
    (hC : (L.map CostClaim.cols).flatten = C) (hc : sumL L CostClaim.c = c) : ColsOK M v j k C c := by
  subst hC hc
  induction L generalizing j with
  | nil => rw [show j = k from Nat.eq_of_beq_eq_true hl]; exact ColsOK.nil M v k
  | cons q L ih =>
    obtain ⟨a, b⟩ := sel_and (show sel (Nat.beq q.j j) (linked CostClaim.j CostClaim.k k L q.k) false = true from hl)
    rw [List.map_cons, List.flatten_cons, sumL_cons, ← Nat.eq_of_beq_eq_true a]; exact ColsOK.append h.1 (ih h.2 b)

/-- The prices of some rows: the value `v`, the norm `n`, and `c` entries -/
structure RowClaim where
  rows : List RowBlock
  tab : List (List (Nat × Seg))
  v : Rat
  n : Rat
  c : Nat
def RowClaim.Holds (M : Model) (s r : Nat) (q : RowClaim) : Prop := RowPiece M s r q.rows q.tab q.v q.n q.c
theorem RowClaim.all {M s r v n c} {B : List RowBlock} {T : List (List (Nat × Seg))} {L : List RowClaim} (h : All (RowClaim.Holds M s r) L)
    (hB : (L.map RowClaim.rows).flatten = B) (hT : (L.map RowClaim.tab).flatten = T) (hv : sumL L RowClaim.v = v) (hn : sumL L RowClaim.n = n)
    (hc : natL L RowClaim.c = c) : RowPiece M s r B T v n c := by
  subst hB hT hv hn hc
  induction L with
  | nil => exact RowPiece.nil M s r
  | cons q L ih => rw [List.map_cons, List.flatten_cons, List.map_cons, List.flatten_cons, sumL_cons, sumL_cons, natL_cons]; exact RowPiece.append h.1 (ih h.2)

/-- The reduced costs of the columns `j` to `k - 1`: they pay `z`, and there are `c` entries. -/
structure ColClaim where
  cols : List Nat
  j : Nat
  k : Nat
  z : Rat
  c : Nat
def ColClaim.Holds (M : Model) (K : Table) (q : ColClaim) : Prop := ColPiece M K q.j q.k q.cols q.z q.c
theorem ColClaim.all {M K j k z c} {C : List Nat} {L : List ColClaim} (h : All (ColClaim.Holds M K) L) (hl : linked ColClaim.j ColClaim.k k L j = true)
    (hC : (L.map ColClaim.cols).flatten = C) (hz : sumL L ColClaim.z = z) (hc : natL L ColClaim.c = c) : ColPiece M K j k C z c := by
  subst hC hz hc
  induction L generalizing j with
  | nil => rw [show j = k from Nat.eq_of_beq_eq_true hl]; exact ColPiece.nil M K k
  | cons q L ih =>
    obtain ⟨a, b⟩ := sel_and (show sel (Nat.beq q.j j) (linked ColClaim.j ColClaim.k k L q.k) false = true from hl)
    rw [List.map_cons, List.flatten_cons, sumL_cons, natL_cons, ← Nat.eq_of_beq_eq_true a]; exact ColPiece.append h.1 (ih h.2 b)

/-- **Plan.** All rows and all columns of the LP hold at the plan, and its cost is exact. -/
theorem plan_of {M : Model} {x : Nat → Rat} {e c : Rat} {m : Nat} (rows : RowsOK M x e M.rows) (cols : ColsOK M x 0 m M.cols c) :
    M.toLP.Feasible e x ∧ M.toLP.obj x = M.off + c / (M.dc : Rat) := by
  obtain ⟨_, h, rfl⟩ := cols
  refine ⟨⟨(M.rows_iff fun r => r.1.Within e (ev r.2 x)).mpr rows, (M.boundList_iff (fun b => b.2.Within 0 (x b.1)) 0 _).mpr h⟩, ?_⟩
  show M.off + ev (M.costList 0 _) x = _
  rw [Model.ev_costList]

/-- **Prices.** The lower bound for every widening `e` of the row sides -/
theorem lower_of {M : Model} {K : Table} {m c d : Nat} {v n z : Rat} (pos : M.pos = true)
    (hu : allF (fun T => Nat.ble (lenK T) (Nat.pow (nat_lit 2) K.u)) K.tab = true)
    (rows : RowPiece M K.s K.r M.rows K.tab.flatten v n c) (cols : ColPiece M K 0 m M.cols z d)
    (count : Nat.ble c d = true) {e : Rat} {x : Nat → Rat} (hx : M.toLP.Feasible e x) :
    M.off + v + z / (M.da : Rat) - e * n ≤ M.toLP.obj x := by
  obtain ⟨pa, pc, _, _⟩ := Model.pos_spec pos
  obtain ⟨sizes, cnt1, low1⟩ := rows
  obtain ⟨_, Q, asc, has, len, low2⟩ := cols
  have low1 := low1 e x ((M.rows_iff fun r => r.1.Within e (ev r.2 x)).mp hx.1)
  have low2 := low2 x ((M.boundList_iff (fun b => b.2.Within 0 (x b.1)) 0 _).mp hx.2)
  have hu : ∀ T ∈ K.tab, T.length ≤ 2 ^ K.u := fun T hT => by have := Nat.le_of_ble_eq_true (allF_spec hu T hT); rw [lenK_eq] at this; exact this
  have hs : ∀ T ∈ K.tab, ∀ t ∈ T, t.length ≤ 2 ^ K.r ∧ ∀ q ∈ t, cnt q.1 ≤ 2 ^ K.s := fun T hT t ht => sizes t (List.mem_flatten.mpr ⟨T, hT, ht⟩)
  have flat : ∀ L : List (List (List (Nat × Seg))), natL L.flatten (fun t => natL t fun q => cnt q.1) = natL L fun T => natL T fun t => natL t fun q => cnt q.1 := by
    intro L
    induction L with
    | nil => rfl
    | cons T L ih => rw [List.flatten_cons, natL_append, natL_cons, ih]
  have perm : Q.Perm K.places := perm_of_nodup asc.nodup (fun p hp => K.mem_places (has p hp)) (by
    rw [K.places_length, ← flat, cnt1, len]; exact Nat.le_of_ble_eq_true count)
  rw [sumL_perm perm, K.sum_places M x hu hs, ← sumL_flatten] at low2
  show _ ≤ M.off + ev (M.costList 0 _) x
  rw [Model.ev_costList]
  generalize M.costSum x 0 (unpack M.wc M.cols) = S at *
  have := Rat.mul_le_mul_of_nonneg_left (show (M.da : Rat) * (v - e * n) + z ≤ M.da / M.dc * S by grind) (Rat.le_of_lt (Rat.inv_pos.mpr pa))
  have e1 : (M.da : Rat)⁻¹ * (M.da * (v - e * n) + z) = v - e * n + z / M.da := by grind
  have e2 : (M.da : Rat)⁻¹ * (M.da / M.dc * S) = S / M.dc := by grind
  rw [e1, e2] at this
  grind

end Excert
