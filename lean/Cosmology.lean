import Init

/-!
# lean-cosmology, Tier 1 floor

This file is Tier 1. It proves real theorems in an abstract
model. It does not touch the bottleneck.
The bottleneck is the Lorentzian PDE and geometry layer:
the Einstein equations on a Lorentzian manifold, the
curvature of the FLRW metric, and perturbation theory,
all of which stay open.

Audit, 2026-11-28: Physlib holds a deep FLRW floor with
15 Cosmology files, 2907 lines, and 107 theorem and lemma
lines. It defines the Friedmann equations, their solutions,
redshift, horizons, and energy conditions. It has no
conformal time, no distance duality, and no inflation.
Mathlib has no cosmology library at the checked paths.

This file does not prove Kerr stability. It does not prove
the Yang-Mills mass gap. It does not prove Navier-Stokes.
It uses standalone Lean core only, no Mathlib import.

Downstream failing example, from Stage 1: a researcher wants
`#check @Cosmology.FLRW.conformalHubble` in Physlib. Lean has
no such identifier in Physlib today. This file does not add
it to Physlib. It builds the abstract layer that a Mathlib
layer would need to state it.
-/

namespace LeanCosmo

universe u

/-- Abstract scalars: an ordered field with a logarithm. -/
structure Scalars (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  sub : R → R → R
  inv : R → R
  div : R → R → R
  le : R → R → Prop
  lt : R → R → Prop
  log : R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  add_neg_cancel : ∀ a, add a (neg a) = zero
  neg_zero : neg zero = zero
  neg_neg : ∀ a, neg (neg a) = a
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  neg_mul : ∀ a b, neg (mul a b) = mul (neg a) b
  mul_neg : ∀ a b, neg (mul a b) = mul a (neg b)
  sub_mul : ∀ a b c, mul (sub a b) c = sub (mul a c) (mul b c)
  mul_sub : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_add : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  add_mul : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  inv_mul_cancel : ∀ a, a ≠ zero → mul (inv a) a = one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  div_eq_mul_inv : ∀ a b, div a b = mul a (inv b)
  inv_mul : ∀ a b, inv (mul a b) = mul (inv a) (inv b)
  inv_inv : ∀ a, inv (inv a) = a
  inv_one : inv one = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  lt_le : ∀ a b, lt a b → le a b
  lt_ne : ∀ a b, lt a b → a ≠ b
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  add_le_add : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  le_add_nonneg : ∀ a b, le zero a → le zero b → le zero (add a b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  mul_nonpos : ∀ a b, le zero a → le b zero → le (mul a b) zero
  mul_le_mul_of_nonneg : ∀ a b c, le zero c → le a b →
    le (mul c a) (mul c b)
  mul_lt_mul_of_pos : ∀ a b c, lt zero c → lt a b →
    lt (mul c a) (mul c b)
  mul_self_nonneg : ∀ a, le zero (mul a a)
  add_pos_of_pos_of_nonneg : ∀ a b, lt zero a → le zero b →
    lt zero (add a b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  inv_nonneg : ∀ a, le zero a → le zero (inv a)
  inv_pos : ∀ a, lt zero a → lt zero (inv a)
  inv_antitone : ∀ a b, lt zero a → le a b → le (inv b) (inv a)
  neg_pos_of_neg : ∀ a, lt a zero → lt zero (neg a)
  neg_neg_of_pos : ∀ a, lt zero a → lt (neg a) zero
  neg_lt_neg : ∀ a b, lt a b → lt (neg b) (neg a)
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  one_pos : lt zero one
  zero_le_one : le zero one
  log_one : log one = zero
  log_mul : ∀ a b, lt zero a → lt zero b →
    log (mul a b) = add (log a) (log b)
  log_inv : ∀ a, lt zero a → log (inv a) = neg (log a)
  log_nonpos : ∀ a, lt zero a → le a one → le (log a) zero
  log_mono : ∀ a b, lt zero a → le a b → le (log a) (log b)

section ScalarLemmas

variable {R : Type u} {s : Scalars R}

/-- Division is multiplication by the inverse. -/
theorem div_eq (a b : R) : s.div a b = s.mul a (s.inv b) :=
  s.div_eq_mul_inv a b

/-- A value divided by itself is one. -/
theorem div_self (a : R) (ha : a ≠ s.zero) : s.div a a = s.one := by
  rw [s.div_eq_mul_inv, s.mul_inv_cancel a ha]

/-- Division by a product cancels one factor. -/
theorem mul_div_cancel (a b : R) (hb : b ≠ s.zero) :
    s.div (s.mul a b) b = a := by
  rw [s.div_eq_mul_inv, s.mul_assoc, s.mul_inv_cancel b hb, s.mul_one]

/-- Division of a product by its first factor cancels it. -/
theorem mul_div_cancel_left (a b : R) (ha : a ≠ s.zero) :
    s.div (s.mul a b) a = b := by
  rw [s.div_eq_mul_inv, s.mul_comm a b, s.mul_assoc,
    s.mul_inv_cancel a ha, s.mul_one]

/-- Division of a positive by a positive is positive. -/
theorem div_pos (a b : R) (ha : s.lt s.zero a) (hb : s.lt s.zero b) :
    s.lt s.zero (s.div a b) := by
  rw [s.div_eq_mul_inv]
  exact s.mul_pos a (s.inv b) ha (s.inv_pos b hb)

/-- The logarithm of a quotient is the difference of logarithms. -/
theorem log_div (a b : R) (ha : s.lt s.zero a) (hb : s.lt s.zero b) :
    s.log (s.div a b) = s.sub (s.log a) (s.log b) := by
  rw [s.div_eq_mul_inv, s.log_mul a (s.inv b) ha (s.inv_pos b hb),
    s.log_inv b hb, s.sub_eq_add_neg]

/-- A quotient below one means the numerator is below the denominator. -/
theorem div_lt_one_of_lt (x y : R) (hy : s.lt s.zero y) (h : s.lt x y) :
    s.lt (s.div x y) s.one := by
  rw [s.div_eq_mul_inv]
  have hy' : y ≠ s.zero := fun h => s.lt_ne s.zero y hy h.symm
  have h2 : s.lt (s.mul (s.inv y) x) (s.mul (s.inv y) y) :=
    s.mul_lt_mul_of_pos x y (s.inv y) (s.inv_pos y hy) h
  rw [s.inv_mul_cancel y hy'] at h2
  rw [s.mul_comm (s.inv y) x] at h2
  exact h2

/-- The square of any value is nonnegative. -/
theorem sq_nonneg (a : R) : s.le s.zero (s.mul a a) :=
  s.mul_self_nonneg a

end ScalarLemmas

section DerivOpsSec

/-- Abstract time derivative, with the rules the proofs below use. -/
structure DerivOps {R : Type u} (s : Scalars R) where
  dt : (R → R) → R → R
  dt_const : ∀ c t, dt (fun _ => c) t = s.zero
  dt_add : ∀ f g t, dt (fun x => s.add (f x) (g x)) t =
    s.add (dt f t) (dt g t)
  dt_mul : ∀ f g t, dt (fun x => s.mul (f x) (g x)) t =
    s.add (s.mul (dt f t) (g t)) (s.mul (f t) (dt g t))
  dt_neg : ∀ f t, dt (fun x => s.neg (f x)) t = s.neg (dt f t)
  dt_inv : ∀ f t, f t ≠ s.zero → dt (fun x => s.inv (f x)) t =
    s.neg (s.div (dt f t) (s.mul (f t) (f t)))

/-- An expansion history: a positive scale factor with a time derivative. -/
structure Expansion {R : Type u} {s : Scalars R} (d : DerivOps s) where
  a : R → R
  a_pos : ∀ t, s.lt s.zero (a t)

variable {R : Type u} {s : Scalars R} {d : DerivOps s}

/-- The Hubble parameter H = a' / a. -/
noncomputable def hubble (e : Expansion d) (t : R) : R :=
  s.div (d.dt e.a t) (e.a t)

/-- The conformal derivative: prime means a times the cosmic derivative. -/
noncomputable def confDt (e : Expansion d) (f : R → R) (t : R) : R :=
  s.mul (e.a t) (d.dt f t)

/-- The conformal Hubble factor H = a' / a, with prime conformal. -/
noncomputable def confHubble (e : Expansion d) (t : R) : R :=
  s.div (confDt e e.a t) (e.a t)

/-- A product rearrangement used for squares. -/
theorem mul_mul_mul_comm (a b c dd : R) :
    s.mul (s.mul a b) (s.mul c dd) = s.mul (s.mul a c) (s.mul b dd) := by
  rw [s.mul_assoc, ← s.mul_assoc b c dd, s.mul_comm b c, s.mul_assoc,
    ← s.mul_assoc]

/-- The conformal derivative of a constant is zero. -/
theorem confDeriv_const (e : Expansion d) (c t : R) :
    confDt e (fun _ => c) t = s.zero := by
  rw [confDt, d.dt_const, s.mul_zero]

/-- The conformal derivative is additive. -/
theorem confDeriv_add (e : Expansion d) (f g : R → R) (t : R) :
    confDt e (fun x => s.add (f x) (g x)) t =
      s.add (confDt e f t) (confDt e g t) := by
  unfold confDt
  rw [d.dt_add, s.add_mul]

/-- The conformal derivative obeys the Leibniz rule. -/
theorem confDeriv_mul (e : Expansion d) (f g : R → R) (t : R) :
    confDt e (fun x => s.mul (f x) (g x)) t =
      s.add (s.mul (confDt e f t) (g t)) (s.mul (f t) (confDt e g t)) := by
  unfold confDt
  rw [d.dt_mul, s.add_mul, ← s.mul_assoc (e.a t) (d.dt f t) (g t),
    ← s.mul_assoc (e.a t) (f t) (d.dt g t),
    s.mul_comm (e.a t) (f t), s.mul_assoc (f t) (e.a t) (d.dt g t)]

/-- The conformal derivative is a times the cosmic derivative, by definition. -/
theorem confDeriv_change (e : Expansion d) (f : R → R) (t : R) :
    confDt e f t = s.mul (e.a t) (d.dt f t) :=
  rfl

/-- The conformal Hubble factor equals the cosmic derivative of a. -/
theorem confHubble_eq_dt (e : Expansion d) (t : R) :
    confHubble e t = d.dt e.a t := by
  have ha : e.a t ≠ s.zero :=
    fun h => s.lt_ne s.zero (e.a t) (e.a_pos t) h.symm
  rw [confHubble, confDt, mul_div_cancel_left (e.a t) (d.dt e.a t) ha]

/-- The conformal Hubble factor equals a times the Hubble parameter. -/
theorem confHubble_eq_mul (e : Expansion d) (t : R) :
    confHubble e t = s.mul (e.a t) (hubble e t) := by
  rw [confHubble_eq_dt, hubble, s.div_eq_mul_inv, ← s.mul_assoc,
    s.mul_comm (e.a t) (d.dt e.a t), s.mul_assoc,
    s.mul_inv_cancel (e.a t)
      (fun h => s.lt_ne s.zero (e.a t) (e.a_pos t) h.symm), s.mul_one]

/-- The first Friedmann equation, in abstract form. -/
def FirstFriedmann (e : Expansion d) (ρ : R → R) (A B C : R) : Prop :=
  ∀ t, s.mul (hubble e t) (hubble e t) =
    s.add (s.add (s.mul A (ρ t))
      (s.mul B (s.inv (s.mul (e.a t) (e.a t))))) C

/-- The conformal Friedmann equation: H^2 equals a^2 times the cosmic right side. -/
theorem confFriedmannSq (e : Expansion d) (ρ : R → R) (A B C : R)
    (hF : FirstFriedmann e ρ A B C) (t : R) :
    s.mul (confHubble e t) (confHubble e t) =
      s.mul (s.mul (e.a t) (e.a t))
        (s.add (s.add (s.mul A (ρ t))
          (s.mul B (s.inv (s.mul (e.a t) (e.a t))))) C) := by
  rw [confHubble_eq_mul, mul_mul_mul_comm, hF t]

/-- The conformal Hubble factor squared is nonnegative. -/
theorem confHubble_sq_nonneg (e : Expansion d) (t : R) :
    s.le s.zero (s.mul (confHubble e t) (confHubble e t)) :=
  s.mul_self_nonneg (confHubble e t)

/-- Conformal time: a function whose cosmic derivative is 1 / a. -/
theorem confDeriv_eta_eq_one (e : Expansion d) (η : R → R)
    (hη : ∀ t, d.dt η t = s.inv (e.a t)) (t : R) :
    confDt e η t = s.one := by
  rw [confDt, hη t, s.mul_inv_cancel (e.a t)
    (fun h => s.lt_ne s.zero (e.a t) (e.a_pos t) h.symm)]

end DerivOpsSec

section Distances

variable {R : Type u} {s : Scalars R} {d : DerivOps s}

/-- The redshift of a source emitting at t and observed at t0. -/
noncomputable def redshift (e : Expansion d) (t0 t : R) : R :=
  s.sub (s.div (e.a t0) (e.a t)) s.one

/-- One plus the redshift is the ratio of the scale factors. -/
theorem one_add_redshift (e : Expansion d) (t0 t : R) :
    s.add s.one (redshift e t0 t) = s.div (e.a t0) (e.a t) := by
  unfold redshift
  rw [s.sub_eq_add_neg, ← s.add_assoc,
    s.add_comm s.one (s.div (e.a t0) (e.a t)), s.add_assoc,
    s.add_neg_cancel, s.add_zero]

/-- A source that emitted when the universe was smaller is redshifted. -/
theorem redshift_pos_of_lt (e : Expansion d) (t0 t : R)
    (h : s.lt (e.a t) (e.a t0)) : s.lt s.zero (redshift e t0 t) := by
  have ha : s.lt s.zero (e.a t) := e.a_pos t
  have ha' : e.a t ≠ s.zero := fun h0 => s.lt_ne s.zero (e.a t) ha h0.symm
  have h1 : s.lt s.one (s.div (e.a t0) (e.a t)) := by
    have h2 : s.lt (s.mul (s.inv (e.a t)) (e.a t))
        (s.mul (s.inv (e.a t)) (e.a t0)) :=
      s.mul_lt_mul_of_pos (e.a t) (e.a t0) (s.inv (e.a t))
        (s.inv_pos (e.a t) ha) h
    rw [s.inv_mul_cancel (e.a t) ha'] at h2
    rw [s.div_eq_mul_inv, s.mul_comm (e.a t0) (s.inv (e.a t))]
    exact h2
  have h3 : s.lt (s.add (s.neg s.one) s.one)
      (s.add (s.neg s.one) (s.div (e.a t0) (e.a t))) :=
    s.add_lt_add_left s.one (s.div (e.a t0) (e.a t)) (s.neg s.one) h1
  rw [s.neg_add_cancel, s.add_comm (s.neg s.one)
    (s.div (e.a t0) (e.a t)), ← s.sub_eq_add_neg] at h3
  exact h3

/-- The luminosity distance, in units where the transverse distance is dM. -/
noncomputable def lumDist {R : Type u} (s : Scalars R) (z dM : R) : R :=
  s.mul (s.add s.one z) dM

/-- The angular-diameter distance. -/
noncomputable def angDist {R : Type u} (s : Scalars R) (z dM : R) : R :=
  s.div dM (s.add s.one z)

/-- Etherington distance duality: d_L equals (1 + z)^2 times d_A. -/
theorem etherington (z dM : R) (hz : s.add s.one z ≠ s.zero) :
    lumDist s z dM =
      s.mul (s.mul (s.add s.one z) (s.add s.one z)) (angDist s z dM) := by
  unfold lumDist angDist
  rw [s.div_eq_mul_inv, mul_mul_mul_comm, s.mul_inv_cancel _ hz,
    s.mul_one]

/-- The gap between luminosity and angular-diameter distance. -/
theorem dist_diff (z dM : R) (hz : s.add s.one z ≠ s.zero) :
    s.sub (lumDist s z dM) (angDist s z dM) =
      s.mul (s.sub (s.mul (s.add s.one z) (s.add s.one z)) s.one)
        (angDist s z dM) := by
  calc s.sub (lumDist s z dM) (angDist s z dM)
      = s.sub (s.mul (s.mul (s.add s.one z) (s.add s.one z))
          (angDist s z dM)) (s.mul s.one (angDist s z dM)) := by
          rw [etherington z dM hz, s.one_mul]
    _ = s.mul (s.sub (s.mul (s.add s.one z) (s.add s.one z)) s.one)
          (angDist s z dM) := by
          rw [← s.sub_mul]

/-- Lookback time adds across intermediate epochs. -/
theorem lookback_add (t0 t1 t2 : R) :
    s.sub t0 t2 = s.add (s.sub t0 t1) (s.sub t1 t2) := by
  calc s.sub t0 t2 = s.add t0 (s.neg t2) := s.sub_eq_add_neg t0 t2
    _ = s.add t0 (s.add (s.add (s.neg t1) t1) (s.neg t2)) := by
        rw [s.neg_add_cancel, s.zero_add]
    _ = s.add (s.add t0 (s.neg t1)) (s.add t1 (s.neg t2)) := by
        rw [s.add_assoc, ← s.add_assoc t0 (s.neg t1)
          (s.add t1 (s.neg t2))]
    _ = s.add (s.sub t0 t1) (s.sub t1 t2) := by
        rw [← s.sub_eq_add_neg, ← s.sub_eq_add_neg]

/-- The Hubble radius 1 / (a H) is positive for an expanding model. -/
theorem hubbleRadius_pos (e : Expansion d) (t : R)
    (hH : s.lt s.zero (hubble e t)) :
    s.lt s.zero (s.div s.one (s.mul (e.a t) (hubble e t))) :=
  div_pos s.one (s.mul (e.a t) (hubble e t)) s.one_pos
    (s.mul_pos (e.a t) (hubble e t) (e.a_pos t) hH)

/-- The Hubble parameter at redshift z, from H0 and the expansion function. -/
noncomputable def hubbleOfZ {R : Type u} (s : Scalars R) (H0 E : R) : R :=
  s.mul H0 E

/-- The expansion function is H(z) / H0. -/
theorem hubbleOfZ_div (H0 E : R) (hH0 : H0 ≠ s.zero) :
    s.div (hubbleOfZ s H0 E) H0 = E :=
  mul_div_cancel_left H0 E hH0

end Distances

section DistanceDualitySteps

variable {R : Type u} {s : Scalars R} {d : DerivOps s}

/-!
## Distance duality at two epochs, and in conformal time

Named result: the Etherington distance-duality relation,
Etherington, "On the definition of distance in general
relativity", Philosophical Magazine, 1933, and Ellis, "Relativistic
cosmology", 1971: for any source, under the usual assumptions of
null-geodesic propagation and photon conservation, the luminosity
distance and the angular-diameter distance obey
d_L = (1 + z)^2 d_A, where z is the source redshift. Textbooks: Weinberg, Gravitation and Cosmology,
Chapter 14, and Peacock, Cosmological Physics, Chapter 3.

The pilot's Distances section proves this relation for an abstract
redshift z and an abstract transverse distance dM. This section
takes the two steps the pilot does not take. First, the redshift
is the pilot's own `redshift e t0 t` of an expansion history, so
1 + z is the scale-factor ratio a(t0) / a(t), and the duality is
stated and proved directly in scale factors. Second, the
transverse distance is built from the pilot's conformal time: for
a conformal time η (a function with cosmic derivative 1 / a, the
hypothesis of `confDeriv_eta_eq_one`), the transverse comoving
distance of a source emitted at t and observed at t0 is
dM = a(t0) (η(t0) - η(t)), the flat case. The section then proves
d_A = a(t) (η(t0) - η(t)) and the duality in that form, with
positivity when the observation conformal time is later.

The algebraic identities in the first part hold for any
function η; only the differential results in the last part use
the conformal-time hypothesis, and those theorems state it as
`hη` and say where it is used.

Not proved here: the Etherington theorem from photon conservation
and the geodesic deviation equation (that is the geometric content
behind the relation, and it needs the Lorentzian layer this repo
names as its bottleneck), curved-space transverse distances, and
the low-redshift expansions (gap G8 in GAP-v01.md).
-/

/-- A difference is positive when the subtrahend is smaller. -/
theorem sub_pos_of_lt (x y : R) (h : s.lt y x) :
    s.lt s.zero (s.sub x y) := by
  have h3 : s.lt (s.add (s.neg y) y) (s.add (s.neg y) x) :=
    s.add_lt_add_left y x (s.neg y) h
  rw [s.neg_add_cancel] at h3
  rw [s.sub_eq_add_neg, s.add_comm x (s.neg y)]
  exact h3

/-- One plus the epoch redshift is positive: it is a ratio of
positive scale factors. -/
theorem one_add_redshift_pos (e : Expansion d) (t0 t : R) :
    s.lt s.zero (s.add s.one (redshift e t0 t)) := by
  rw [one_add_redshift]
  exact div_pos (e.a t0) (e.a t) (e.a_pos t0) (e.a_pos t)

/-- One plus the epoch redshift is nonzero. -/
theorem one_add_redshift_ne_zero (e : Expansion d) (t0 t : R) :
    s.add s.one (redshift e t0 t) ≠ s.zero :=
  fun h => s.lt_ne s.zero (s.add s.one (redshift e t0 t))
    (one_add_redshift_pos e t0 t) h.symm

/-- The luminosity distance of a source emitted at t and observed
at t0, with transverse distance dM. -/
noncomputable def lumDistAt (e : Expansion d) (t0 t dM : R) : R :=
  lumDist s (redshift e t0 t) dM

/-- The angular-diameter distance of the same source. -/
noncomputable def angDistAt (e : Expansion d) (t0 t dM : R) : R :=
  angDist s (redshift e t0 t) dM

/-- The epoch luminosity distance is the scale-factor ratio times
the transverse distance. -/
theorem lumDistAt_eq (e : Expansion d) (t0 t dM : R) :
    lumDistAt e t0 t dM = s.mul (s.div (e.a t0) (e.a t)) dM := by
  unfold lumDistAt lumDist
  rw [one_add_redshift]

/-- The epoch angular-diameter distance is the transverse distance
divided by the scale-factor ratio. -/
theorem angDistAt_eq (e : Expansion d) (t0 t dM : R) :
    angDistAt e t0 t dM = s.div dM (s.div (e.a t0) (e.a t)) := by
  unfold angDistAt angDist
  rw [one_add_redshift]

/-- Etherington duality at two epochs: the luminosity distance is
the squared scale-factor ratio times the angular-diameter
distance. This is the pilot's `etherington` with the redshift
replaced by the expansion history's own redshift. -/
theorem etherington_at_epochs (e : Expansion d) (t0 t dM : R) :
    lumDistAt e t0 t dM =
      s.mul (s.mul (s.div (e.a t0) (e.a t)) (s.div (e.a t0) (e.a t)))
        (angDistAt e t0 t dM) := by
  have h := etherington (redshift e t0 t) dM
    (one_add_redshift_ne_zero e t0 t)
  rw [one_add_redshift] at h
  exact h

/-- The epoch luminosity distance is positive for a positive
transverse distance. -/
theorem lumDistAt_pos (e : Expansion d) (t0 t dM : R)
    (hdM : s.lt s.zero dM) : s.lt s.zero (lumDistAt e t0 t dM) := by
  rw [lumDistAt_eq]
  exact s.mul_pos _ _ (div_pos _ _ (e.a_pos t0) (e.a_pos t)) hdM

/-- The epoch angular-diameter distance is positive for a positive
transverse distance. -/
theorem angDistAt_pos (e : Expansion d) (t0 t dM : R)
    (hdM : s.lt s.zero dM) : s.lt s.zero (angDistAt e t0 t dM) := by
  rw [angDistAt_eq]
  exact div_pos _ _ hdM (div_pos _ _ (e.a_pos t0) (e.a_pos t))

/-- The conformal time difference between emission at t and
observation at t0. Conformal time itself is any η with cosmic
derivative 1 / a, as in `confDeriv_eta_eq_one`. -/
noncomputable def confDist {R : Type u} (s : Scalars R) (η : R → R)
    (t0 t : R) : R :=
  s.sub (η t0) (η t)

/-- The transverse comoving distance in the flat conformal model:
the observation scale factor times the conformal time
difference. -/
noncomputable def transverseDist {R : Type u} (s : Scalars R)
    {d : DerivOps s} (e : Expansion d) (η : R → R) (t0 t : R) : R :=
  s.mul (e.a t0) (confDist s η t0 t)

/-- Conformal time differences add across an intermediate epoch. -/
theorem confDist_add (η : R → R) (t0 t1 t2 : R) :
    confDist s η t0 t2 =
      s.add (confDist s η t0 t1) (confDist s η t1 t2) :=
  lookback_add (η t0) (η t1) (η t2)

/-- The conformal time difference of an epoch with itself is
zero. -/
theorem confDist_self (η : R → R) (t : R) :
    confDist s η t t = s.zero := by
  unfold confDist
  rw [s.sub_eq_add_neg, s.add_neg_cancel]

/-- A later observation conformal time gives a positive conformal
time difference. -/
theorem confDist_pos (η : R → R) (t0 t : R)
    (h : s.lt (η t) (η t0)) : s.lt s.zero (confDist s η t0 t) :=
  sub_pos_of_lt (η t0) (η t) h

/-- The transverse distance is positive when the observation
conformal time is later than the emission conformal time. -/
theorem transverseDist_pos (e : Expansion d) (η : R → R) (t0 t : R)
    (h : s.lt (η t) (η t0)) :
    s.lt s.zero (transverseDist s e η t0 t) := by
  unfold transverseDist
  exact s.mul_pos _ _ (e.a_pos t0) (confDist_pos η t0 t h)

/-- The inverse of a quotient is the flipped quotient. -/
theorem div_inv_eq (x y : R) : s.inv (s.div x y) = s.div y x := by
  rw [s.div_eq_mul_inv, s.inv_mul, s.inv_inv, s.div_eq_mul_inv,
    s.mul_comm]

/-- Dividing a product by a quotient of its first factor cancels
that factor. -/
theorem div_mul_div_eq (x y z : R) (hx : x ≠ s.zero) :
    s.div (s.mul x y) (s.div x z) = s.mul z y := by
  calc s.div (s.mul x y) (s.div x z)
      = s.mul (s.mul x y) (s.div z x) := by
          rw [s.div_eq_mul_inv, div_inv_eq]
    _ = s.mul (s.mul x y) (s.mul z (s.inv x)) := by
          rw [s.div_eq_mul_inv]
    _ = s.mul x (s.mul y (s.mul z (s.inv x))) := by
          rw [s.mul_assoc]
    _ = s.mul x (s.mul (s.mul y z) (s.inv x)) := by
          rw [← s.mul_assoc y z (s.inv x)]
    _ = s.mul x (s.mul (s.inv x) (s.mul y z)) := by
          rw [s.mul_comm (s.mul y z) (s.inv x)]
    _ = s.mul (s.mul x (s.inv x)) (s.mul y z) := by
          rw [s.mul_assoc]
    _ = s.mul z y := by
          rw [s.mul_inv_cancel x hx, s.one_mul, s.mul_comm]

/-- In the flat conformal model, the angular-diameter distance is
the emission scale factor times the conformal time difference:
d_A = a(t) (η(t0) - η(t)). The observation scale factor in the
transverse distance cancels against the scale-factor ratio. -/
theorem angDistAt_transverse (e : Expansion d) (η : R → R)
    (t0 t : R) :
    angDistAt e t0 t (transverseDist s e η t0 t) =
      s.mul (e.a t) (confDist s η t0 t) := by
  have ha : e.a t0 ≠ s.zero :=
    fun h => s.lt_ne s.zero (e.a t0) (e.a_pos t0) h.symm
  unfold transverseDist
  rw [angDistAt_eq, div_mul_div_eq _ _ _ ha]

/-- In the flat conformal model, the luminosity distance is the
observation scale factor times one plus the redshift, times the
conformal time difference: d_L = a(t0) (1 + z) (η(t0) - η(t)),
with 1 + z written as the scale-factor ratio. -/
theorem lumDistAt_transverse (e : Expansion d) (η : R → R)
    (t0 t : R) :
    lumDistAt e t0 t (transverseDist s e η t0 t) =
      s.mul (s.mul (e.a t0) (s.div (e.a t0) (e.a t)))
        (confDist s η t0 t) := by
  unfold transverseDist
  rw [lumDistAt_eq, ← s.mul_assoc, s.mul_comm (s.div (e.a t0) (e.a t))
    (e.a t0), s.mul_assoc]

/-- Etherington duality in the flat conformal model: the
luminosity distance is the squared scale-factor ratio times the
emission scale factor times the conformal time difference. -/
theorem etherington_at_transverse (e : Expansion d) (η : R → R)
    (t0 t : R) :
    lumDistAt e t0 t (transverseDist s e η t0 t) =
      s.mul (s.mul (s.div (e.a t0) (e.a t)) (s.div (e.a t0) (e.a t)))
        (s.mul (e.a t) (confDist s η t0 t)) := by
  rw [etherington_at_epochs, angDistAt_transverse]

/-- The conformal-model luminosity distance is positive when the
observation conformal time is later. -/
theorem lumDistAt_transverse_pos (e : Expansion d) (η : R → R)
    (t0 t : R) (h : s.lt (η t) (η t0)) :
    s.lt s.zero (lumDistAt e t0 t (transverseDist s e η t0 t)) :=
  lumDistAt_pos e t0 t _ (transverseDist_pos e η t0 t h)

/-- The conformal-model angular-diameter distance is positive when
the observation conformal time is later. -/
theorem angDistAt_transverse_pos (e : Expansion d) (η : R → R)
    (t0 t : R) (h : s.lt (η t) (η t0)) :
    s.lt s.zero (angDistAt e t0 t (transverseDist s e η t0 t)) :=
  angDistAt_pos e t0 t _ (transverseDist_pos e η t0 t h)

/-!
### The differential step, in conformal time

The algebraic identities above hold for any function η. The
theorems in this part use the conformal-time hypothesis itself,
`hη : ∀ t, d.dt η t = s.inv (e.a t)` (η has cosmic derivative
1 / a, the hypothesis of `confDeriv_eta_eq_one`), and they fail
for arbitrary η. They are the pilot-form differential distance
relations: the emission-time derivative of the transverse
distance is minus one plus the redshift, the observation-time
conformal derivative of the conformal time difference is one,
and the angular-diameter distance obeys the pilot form of the
Etherington differential equation, d(d_A)/dt = H d_A - 1 in
cosmic time, with its turnover condition H d_A = 1. Named
sources: Etherington 1933 and Ellis 1971 as above, and Peacock,
Cosmological Physics, Chapter 3, for the angular-diameter
distance turnover.
-/

/-- The derivative of a constant minus a function is minus the
derivative of the function. -/
theorem dt_sub_const_left (c : R) (f : R → R) (t : R) :
    d.dt (fun x => s.sub c (f x)) t = s.neg (d.dt f t) := by
  have hfun : (fun x => s.sub c (f x)) =
      (fun x => s.add c (s.neg (f x))) :=
    funext fun x => s.sub_eq_add_neg c (f x)
  rw [hfun, d.dt_add, d.dt_const, d.dt_neg, s.zero_add]

/-- The derivative of a function minus a constant is the
derivative of the function. -/
theorem dt_sub_const_right (c : R) (f : R → R) (t : R) :
    d.dt (fun x => s.sub (f x) c) t = d.dt f t := by
  have hfun : (fun x => s.sub (f x) c) =
      (fun x => s.add (f x) (s.neg c)) :=
    funext fun x => s.sub_eq_add_neg (f x) c
  rw [hfun, d.dt_add, d.dt_const, s.add_zero]

/-- The derivative of a constant multiple is the constant times
the derivative. -/
theorem dt_const_mul (c : R) (f : R → R) (t : R) :
    d.dt (fun x => s.mul c (f x)) t = s.mul c (d.dt f t) := by
  rw [d.dt_mul, d.dt_const, s.zero_mul, s.zero_add]

/-- A difference is zero exactly when the two values are equal. -/
theorem sub_eq_zero_iff (x y : R) : s.sub x y = s.zero ↔ x = y := by
  constructor
  · intro h
    have h2 : s.add (s.sub x y) y = s.add s.zero y := by rw [h]
    rw [s.sub_eq_add_neg, s.add_assoc, s.neg_add_cancel, s.add_zero,
      s.zero_add] at h2
    exact h2
  · intro h
    rw [h, s.sub_eq_add_neg, s.add_neg_cancel]

/-- The emission-time derivative of the transverse distance is
minus the scale-factor ratio, under the conformal-time
hypothesis. The conformal hypothesis is used: for arbitrary η
the derivative is -a(t0) η'(t), not -(1 + z). -/
theorem dt_transverseDist_emission (e : Expansion d) (η : R → R)
    (hη : ∀ t, d.dt η t = s.inv (e.a t)) (t0 t : R) :
    d.dt (fun x => transverseDist s e η t0 x) t =
      s.neg (s.div (e.a t0) (e.a t)) := by
  have h1 : d.dt (fun x => transverseDist s e η t0 x) t =
      s.mul (e.a t0) (s.neg (d.dt η t)) := by
    unfold transverseDist confDist
    rw [dt_const_mul, dt_sub_const_left]
  rw [h1, hη t, ← s.mul_neg, s.div_eq_mul_inv]

/-- The same derivative, written as minus one plus the epoch
redshift. -/
theorem dt_transverseDist_emission_redshift (e : Expansion d)
    (η : R → R) (hη : ∀ t, d.dt η t = s.inv (e.a t)) (t0 t : R) :
    d.dt (fun x => transverseDist s e η t0 x) t =
      s.neg (s.add s.one (redshift e t0 t)) := by
  rw [dt_transverseDist_emission e η hη t0 t, one_add_redshift]

/-- The conformal derivative of the conformal time difference,
as a function of the observation time, is one. This is the
conformal-time characterization applied to the difference:
confDeriv_eta_eq_one for η itself is the pilot's theorem, and
the constant emission term drops out. -/
theorem confDt_confDist_left (e : Expansion d) (η : R → R)
    (hη : ∀ t, d.dt η t = s.inv (e.a t)) (t0 t : R) :
    confDt e (fun x => confDist s η x t) t0 = s.one := by
  have ha : e.a t0 ≠ s.zero :=
    fun h => s.lt_ne s.zero (e.a t0) (e.a_pos t0) h.symm
  unfold confDt confDist
  rw [dt_sub_const_right, hη t0, s.mul_inv_cancel _ ha]

/-- The angular-diameter distance in the flat conformal model,
as a function of the emission time: the emission scale factor
times the conformal time difference. This is the right side of
`angDistAt_transverse`, named so the differential equation
below reads as a statement about d_A itself. -/
noncomputable def angDistConf {R : Type u} (s : Scalars R)
    {d : DerivOps s} (e : Expansion d) (η : R → R) (t0 t : R) : R :=
  s.mul (e.a t) (confDist s η t0 t)

/-- The named conformal angular-diameter distance is the epoch
angular-diameter distance at the transverse distance. -/
theorem angDistConf_eq_angDistAt (e : Expansion d) (η : R → R)
    (t0 t : R) :
    angDistConf s e η t0 t =
      angDistAt e t0 t (transverseDist s e η t0 t) := by
  unfold angDistConf
  rw [angDistAt_transverse]

/-- The Etherington differential equation in pilot form: the
cosmic-time derivative of the angular-diameter distance is
H times d_A minus one, under the conformal-time hypothesis.
Both terms use the hypothesis: the -1 is a(t) η'(t) with
η'(t) = 1 / a(t), and H d_A is the scale-factor term. For
arbitrary η the derivative is a'(t) Δη - a(t) η'(t) instead. -/
theorem dt_angDistConf (e : Expansion d) (η : R → R)
    (hη : ∀ t, d.dt η t = s.inv (e.a t)) (t0 t : R) :
    d.dt (fun x => angDistConf s e η t0 x) t =
      s.sub (s.mul (hubble e t) (angDistConf s e η t0 t)) s.one := by
  have ha : e.a t ≠ s.zero :=
    fun h => s.lt_ne s.zero (e.a t) (e.a_pos t) h.symm
  have hH : s.mul (hubble e t) (angDistConf s e η t0 t) =
      s.mul (d.dt e.a t) (confDist s η t0 t) := by
    unfold angDistConf hubble
    calc s.mul (s.div (d.dt e.a t) (e.a t))
          (s.mul (e.a t) (confDist s η t0 t))
        = s.mul (d.dt e.a t)
            (s.mul (s.inv (e.a t)) (s.mul (e.a t)
              (confDist s η t0 t))) := by
              rw [s.div_eq_mul_inv, s.mul_assoc]
      _ = s.mul (d.dt e.a t)
            (s.mul (s.mul (s.inv (e.a t)) (e.a t))
              (confDist s η t0 t)) := by
              rw [← s.mul_assoc (s.inv (e.a t)) (e.a t)
                (confDist s η t0 t)]
      _ = s.mul (d.dt e.a t) (confDist s η t0 t) := by
            rw [s.inv_mul_cancel _ ha, s.one_mul]
  have h1 : d.dt (fun x => angDistConf s e η t0 x) t =
      s.add (s.mul (d.dt e.a t) (confDist s η t0 t))
        (s.mul (e.a t) (s.neg (d.dt η t))) := by
    unfold angDistConf confDist
    rw [d.dt_mul, dt_sub_const_left]
  rw [h1, hη t, ← s.mul_neg, s.mul_inv_cancel _ ha, ← hH,
    s.sub_eq_add_neg]

/-- Turnover: the angular-diameter distance is stationary in
emission time exactly when H times d_A is one, under the
conformal-time hypothesis. This is the pilot form of the
angular-diameter distance turnover. -/
theorem dt_angDistConf_eq_zero_iff (e : Expansion d) (η : R → R)
    (hη : ∀ t, d.dt η t = s.inv (e.a t)) (t0 t : R) :
    d.dt (fun x => angDistConf s e η t0 x) t = s.zero ↔
      s.mul (hubble e t) (angDistConf s e η t0 t) = s.one := by
  rw [dt_angDistConf e η hη t0 t, sub_eq_zero_iff]

end DistanceDualitySteps


section Inflation

variable {R : Type u} {s : Scalars R} {d : DerivOps s}

/-- The acceleration a'' / a. -/
noncomputable def accel (e : Expansion d) (t : R) : R :=
  s.div (d.dt (d.dt e.a) t) (e.a t)

/-- The second Friedmann equation, in abstract form. -/
def SecondFriedmann (e : Expansion d) (M : R → R) (K : R) : Prop :=
  ∀ t, accel e t = s.neg (s.mul K (M t))

/-- Negative matter combination means positive acceleration. -/
theorem accel_pos_of_neg (e : Expansion d) (M : R → R) (K : R)
    (hK : s.lt s.zero K) (hF : SecondFriedmann e M K) (t : R)
    (hM : s.lt (M t) s.zero) : s.lt s.zero (accel e t) := by
  rw [hF t]
  have h1 : s.lt (s.mul K (M t)) (s.mul K s.zero) :=
    s.mul_lt_mul_of_pos (M t) s.zero K hK hM
  rw [s.mul_zero] at h1
  exact s.neg_pos_of_neg (s.mul K (M t)) h1

/-- The first slow-roll parameter epsilon = -H' / H^2. -/
noncomputable def slowroll (e : Expansion d) (t : R) : R :=
  s.neg (s.div (d.dt (hubble e) t)
    (s.mul (hubble e t) (hubble e t)))

/-- Slow roll holds when the Hubble rate falls slower than H^2. -/
theorem slowroll_lt_one (e : Expansion d) (t : R)
    (hH2 : s.lt s.zero (s.mul (hubble e t) (hubble e t)))
    (hH : s.lt (s.neg (s.mul (hubble e t) (hubble e t)))
      (d.dt (hubble e) t)) :
    s.lt (slowroll e t) s.one := by
  have hH' : s.mul (hubble e t) (hubble e t) ≠ s.zero :=
    fun h0 => s.lt_ne s.zero (s.mul (hubble e t) (hubble e t)) hH2 h0.symm
  have hdiv : s.lt (s.neg s.one)
      (s.div (d.dt (hubble e) t) (s.mul (hubble e t) (hubble e t))) := by
    have h2 : s.lt (s.mul (s.inv (s.mul (hubble e t) (hubble e t)))
          (s.neg (s.mul (hubble e t) (hubble e t))))
        (s.mul (s.inv (s.mul (hubble e t) (hubble e t)))
          (d.dt (hubble e) t)) :=
      s.mul_lt_mul_of_pos (s.neg (s.mul (hubble e t) (hubble e t)))
        (d.dt (hubble e) t) (s.inv (s.mul (hubble e t) (hubble e t)))
        (s.inv_pos _ hH2) hH
    rw [s.mul_comm (s.inv (s.mul (hubble e t) (hubble e t)))
        (s.neg (s.mul (hubble e t) (hubble e t))),
      ← s.neg_mul, s.mul_inv_cancel _ hH'] at h2
    rw [s.div_eq_mul_inv, s.mul_comm (d.dt (hubble e) t)
      (s.inv (s.mul (hubble e t) (hubble e t)))]
    exact h2
  have h3 : s.lt (s.neg (s.div (d.dt (hubble e) t)
      (s.mul (hubble e t) (hubble e t)))) (s.neg (s.neg s.one)) :=
    s.neg_lt_neg (s.neg s.one)
      (s.div (d.dt (hubble e) t) (s.mul (hubble e t) (hubble e t))) hdiv
  rw [s.neg_neg] at h3
  exact h3

/-- The number of e-folds between two scale factors. -/
noncomputable def efolds {R : Type u} (s : Scalars R) (a0 a1 : R) : R :=
  s.log (s.div a1 a0)

/-- E-folds are the difference of the logarithms. -/
theorem efolds_eq (a0 a1 : R) (ha0 : s.lt s.zero a0)
    (ha1 : s.lt s.zero a1) :
    efolds s a0 a1 = s.sub (s.log a1) (s.log a0) :=
  log_div a1 a0 ha1 ha0

/-- A quotient of quotients telescopes. -/
theorem div_mul_div (a2 a1 a0 : R) (ha1 : a1 ≠ s.zero) :
    s.mul (s.div a2 a1) (s.div a1 a0) = s.div a2 a0 := by
  rw [s.div_eq_mul_inv, s.div_eq_mul_inv, s.div_eq_mul_inv,
    s.mul_assoc a2 (s.inv a1) (s.mul a1 (s.inv a0)),
    ← s.mul_assoc (s.inv a1) a1 (s.inv a0), s.inv_mul_cancel a1 ha1,
    s.one_mul]

/-- E-folds add across an intermediate epoch. -/
theorem efolds_add (a0 a1 a2 : R) (ha0 : s.lt s.zero a0)
    (ha1 : s.lt s.zero a1) (ha2 : s.lt s.zero a2) :
    efolds s a0 a2 =
      s.add (efolds s a0 a1) (efolds s a1 a2) := by
  unfold efolds
  rw [← div_mul_div a2 a1 a0
    (fun h0 => s.lt_ne s.zero a1 ha1 h0.symm),
    s.log_mul (s.div a2 a1) (s.div a1 a0)
      (div_pos a2 a1 ha2 ha1) (div_pos a1 a0 ha1 ha0), s.add_comm]

/-- De Sitter expansion gives N = H times the time span. -/
theorem desitter_efolds (a0 E H Δt : R) (ha0 : a0 ≠ s.zero)
    (hlog : s.log E = s.mul H Δt) :
    efolds s a0 (s.mul a0 E) = s.mul H Δt := by
  unfold efolds
  rw [mul_div_cancel_left a0 E ha0, hlog]

end Inflation

section Examples

variable {R : Type u} {s : Scalars R} {d : DerivOps s}

/-- Every value is at most itself. -/
example (x : R) : s.le x x := s.le_refl x

/-- The conformal Hubble factor equals a times the Hubble parameter. -/
example (e : Expansion d) (t : R) :
    confHubble e t = s.mul (e.a t) (hubble e t) :=
  confHubble_eq_mul e t

/-- Etherington duality, as a compiled example. -/
example (z dM : R) (hz : s.add s.one z ≠ s.zero) :
    lumDist s z dM =
      s.mul (s.mul (s.add s.one z) (s.add s.one z)) (angDist s z dM) :=
  etherington z dM hz

end Examples

#print axioms div_eq
#print axioms div_self
#print axioms mul_div_cancel
#print axioms mul_div_cancel_left
#print axioms div_pos
#print axioms log_div
#print axioms div_lt_one_of_lt
#print axioms sq_nonneg
#print axioms mul_mul_mul_comm
#print axioms confDeriv_const
#print axioms confDeriv_add
#print axioms confDeriv_mul
#print axioms confDeriv_change
#print axioms confHubble_eq_dt
#print axioms confHubble_eq_mul
#print axioms confFriedmannSq
#print axioms confHubble_sq_nonneg
#print axioms confDeriv_eta_eq_one
#print axioms one_add_redshift
#print axioms redshift_pos_of_lt
#print axioms etherington
#print axioms dist_diff
#print axioms lookback_add
#print axioms hubbleRadius_pos
#print axioms hubbleOfZ_div
#print axioms accel_pos_of_neg
#print axioms slowroll_lt_one
#print axioms efolds_eq
#print axioms div_mul_div
#print axioms efolds_add
#print axioms desitter_efolds
#print axioms sub_pos_of_lt
#print axioms one_add_redshift_pos
#print axioms one_add_redshift_ne_zero
#print axioms lumDistAt_eq
#print axioms angDistAt_eq
#print axioms etherington_at_epochs
#print axioms lumDistAt_pos
#print axioms angDistAt_pos
#print axioms confDist_add
#print axioms confDist_self
#print axioms confDist_pos
#print axioms transverseDist_pos
#print axioms div_inv_eq
#print axioms div_mul_div_eq
#print axioms angDistAt_transverse
#print axioms lumDistAt_transverse
#print axioms etherington_at_transverse
#print axioms lumDistAt_transverse_pos
#print axioms angDistAt_transverse_pos
#print axioms dt_sub_const_left
#print axioms dt_sub_const_right
#print axioms dt_const_mul
#print axioms sub_eq_zero_iff
#print axioms dt_transverseDist_emission
#print axioms dt_transverseDist_emission_redshift
#print axioms confDt_confDist_left
#print axioms angDistConf_eq_angDistAt
#print axioms dt_angDistConf
#print axioms dt_angDistConf_eq_zero_iff

end LeanCosmo
