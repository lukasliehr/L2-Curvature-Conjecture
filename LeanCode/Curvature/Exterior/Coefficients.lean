import Curvature.Exterior.Coefficients.Tail
import Curvature.Exterior.Coefficients.Control
import Curvature.Exterior.Curvature
import Curvature.Exterior.PhaseScales

/-!
# Coefficients on a full normal prefix

Theorem 70.22 (`st:a16-exterior:coefficients`). The thresholds are
fixed by ellipticity, the low size bound and the data through order
three. All higher costs are fixed before the particular prefix. The
curvature norm can be evaluated using any normal extension at either
time cap.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Coefficients

open Einstein (SpatialVector point)
open Einstein.BottomConstraints (NormalExtension ambient)

def CurvatureBound (f : Fields) (j m : ℕ) (U : Set SpatialVector) (C : ℝ) : Prop :=
  ∀ t ∈ Icc 0 f.S, ∀ x ∈ U, ∀ A : NormalExtension f.S univ f.n f.g, point t x ∈ A.V →
    f.observerLength (point t x) (Chart.curvatureJet (ambient A.N A.G) m (point t x)) ≤
      C * radius j ^ (-(m:ℝ) - 5/2) * f.e j

/-- All orders use one enlarged sequence, one radius threshold and
one amplitude threshold. The inner annulus is included by restriction. -/
structure Witness (p : Parameters) (jb : ℕ) (ηb : ℝ) (B : ℕ → ℝ) : Prop where
  large : 8 ≤ radius jb
  small : ηb ∈ Ioc (0:ℝ) 1
  positive : ∀ m, 0 < B m
  envelope : ∀ {η f}, Prefix p η f → η ≤ ηb →
    ∃ h : Memℓp (enlargedEnvelope η f.e) 2,
      ‖(⟨enlargedEnvelope η f.e,h⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ≤
        p.K * η + Real.sqrt 2 * η^2
  estimates : ∀ {η f}, Prefix p η f → η ≤ ηb → ∀ j, radius jb ≤ radius j →
    ∀ (m : ℕ) (U : Set SpatialVector), U ⊆ buffer (radius j) 3 →
      Bounds f η j m U (B m) ∧ (m ≤ 1 → CurvatureBound f j m U (B m))

variable {p : Parameters} {η : ℝ} {f : Fields} {j jb m : ℕ} {U : Set SpatialVector}
    {B : ℕ → ℝ} {ηb Λ K : ℝ} {low : ℕ → ℝ}

theorem Witness.annular (h : Witness p jb ηb B) (d : Prefix p η f) (he : η ≤ ηb)
    (hj : radius jb ≤ radius j) (m : ℕ) :
    Bounds f η j m (annulus (radius j)) (B m) ∧
      (m ≤ 1 → CurvatureBound f j m (annulus (radius j)) (B m)) :=
  h.estimates d he j hj m _ (nested (radius_pos j).le).1

theorem Bounds.mono {a b : ℝ} (h : Bounds f η j m U a) (d : Input p η f) (hab : a ≤ b) :
    Bounds f η j m U b :=
  ⟨fun t ht => (h.forms t ht).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hab (PhaseScales.enlarged_nonneg d j))),
    fun t ht => (h.lapse t ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hab (delta_mem d j).1))⟩

namespace Tail

variable (T : Tail Λ K low) (hΛ : 1 ≤ Λ) (hK : 1 ≤ K)

def bound (A : ℕ → ℝ) (m : ℕ) :=
  max (control m T.H hΛ hK T.time (T.one_le_cap A m)).choose
    (CurvatureModel.constant m 2 (T.M A 0) (T.M A (m+2)))

theorem bound_pos (A : ℕ → ℝ) (m : ℕ) : 0 < T.bound hΛ hK A m :=
  (control m T.H hΛ hK T.time (T.one_le_cap A m)).choose_spec.1.trans_le (le_max_left _ _)

theorem bound_congr {A A' : ℕ → ℝ} {m : ℕ} (he : ∀ i ≤ m+10, A i = A' i) :
    T.bound hΛ hK A m = T.bound hΛ hK A' m := by
  have hc := T.cap_congr (m := m) (A := A) (A' := A') (fun i hi => he i (by omega))
  have hg (i) (hi : i ≤ m+2) :=
    T.depends A A' i (fun k hk => he k (by omega))
  unfold bound
  rw [hg 0 (by omega),hg (m+2) le_rfl]
  congr 1
  exact congrArg (fun r : {r : ℝ // 1 ≤ r} => (control m T.H hΛ hK T.time r.property).choose)
    (show (⟨_,T.one_le_cap A m⟩ : {r : ℝ // 1 ≤ r}) = ⟨_,T.one_le_cap A' m⟩ from Subtype.ext hc)

theorem witness (hp : p.Λ = Λ) (hk : p.K = K) (ha : ∀ i ≤ 3, p.A i = low i) :
    Witness p (T.start+2) T.ηb (T.bound hΛ hK p.A) := by
  have hr := T.large.trans (radius_mono (fourfold T.start).1)
  refine ⟨hr,T.threshold,T.bound_pos hΛ hK _,fun {_ _} d _ =>
    Exterior.envelope (zero_le_one.trans p.size) d.input.small.1 d.input.square,?_⟩
  intro η f d hη j hj m U hs
  have hj' : T.start ≤ j := (fourfold T.start).1.trans
    ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).le_iff_le.mp hj)
  have hc := T.charts hp hk ha d hη
  have h := (control m T.H hΛ hK T.time (T.one_le_cap p.A m)).choose_spec.2
    hk hp d.input hc (T.le_cap _ m) hj' hs
  refine ⟨h.mono d.input (le_max_left _ _),?_⟩
  intro _ t ht x hx A hA
  obtain ⟨_,h₁,h₀⟩ := nested (radius_pos j).le
  obtain ⟨e,Y,hY⟩ := hc j hj' x (h₀ (h₁ (hs hx)))
  exact (CurvatureModel.estimate e hY.small m ht A hA).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg (radius_pos j).le _)) (d.input.nonneg j))

end Tail

theorem coefficients (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (low : ℕ → ℝ) (ha : 0 ≤ low 3) :
    ∃ (jb : ℕ) (ηb : ℝ) (B : (ℕ → ℝ) → ℕ → ℝ),
      (∀ A A' m, (∀ i ≤ m+10, A i = A' i) → B A m = B A' m) ∧
      ∀ p : Parameters, p.Λ = Λ → p.K = K → (∀ i ≤ 3, p.A i = low i) →
        Witness p jb ηb (B p.A) := by
  obtain ⟨T⟩ := tail hΛ hK low ha
  exact ⟨T.start+2,T.ηb,T.bound hΛ hK,fun _ _ _ he => T.bound_congr hΛ hK he,
    fun _ => T.witness hΛ hK⟩

end Curvature.Exterior.Coefficients
