import Curvature.Strategy.Framed.Estimates.Acceleration
import Curvature.Strategy.Framed.Estimates.Charts
import Curvature.Strategy.Framed.Estimates.SpatialHessian
import Curvature.Strategy.Framed.Estimates.TimeHessian

/-!
# Uniform critical lapse estimates

Theorem `st:a20-reference-lapse:critical`. The comparison of the metrics gives one chart with the
fixed tolerances on every leaf, where the vacuum budget, the lower lapse bounds, the two critical
Hessian estimates and the acceleration estimate apply in this order. The bounds on the leaves give
the mixed norms over every interval `[0,r]` with the same constant.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Framed (len)
open Bel (ChartPoint)
open Green.LogLapse (K dK P)
open Harmonic (X volumeMeasure)
open LeafHessian (HessianData Tolerances initialTolerance initialTolerance_pos numerical_tolerances
  timeTolerance timeTolerance_pos)
open ReferenceLapse (ambientLength chartTolerance chartTolerance_pos)

local notation "S" => 𝓘(ℝ,X)

namespace Framed

variable {s : ℝ} (B : Framed s) {t r : ℝ}

section Norms

/-- The `L^p` norm over the leaf at time t of a length given on every leaf, zero for other t. -/
def sliceNorm (F : ∀ t, t ∈ Icc 0 s → X → ℝ) (p : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ⨆ ht : t ∈ Icc 0 s, eLpNorm (F t ht) p (volumeMeasure (B.leaf_riemannian ht))

/-- The ordinary supremum over the leaf at time t of a length given on every leaf. -/
def sliceSup (F : ∀ t, t ∈ Icc 0 s → X → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (ht : t ∈ Icc 0 s) (x : X), ENNReal.ofReal (F t ht x)

/-- The norm `L^∞_t` over `[0,r]` of a quantity of the leaves. -/
def essentialTime (r : ℝ) (φ : ℝ → ℝ≥0∞) : ℝ≥0∞ := eLpNorm φ ⊤ (volume.restrict (Icc 0 r))

/-- The length `|∇f|` on the leaves. -/
def gradientLength (f : ChartPoint → ℝ) (t : ℝ) (ht : t ∈ Icc 0 s) : X → ℝ :=
  (B.leaf_riemannian ht).differentialNorm fun x => f (t,x)

/-- The length `|∇²f|` on the leaves. -/
def hessianLength (f : ChartPoint → ℝ) (t : ℝ) (ht : t ∈ Icc 0 s) : X → ℝ :=
  P (B.leaf_riemannian ht) fun x => f (t,x)

/-- The length `|∇³f|` on the leaves. -/
def thirdLength (f : ChartPoint → ℝ) (t : ℝ) (ht : t ∈ Icc 0 s) : X → ℝ :=
  dK (B.leaf_riemannian ht)
    (Tensor.hessian Initial.basis (B.leaf_riemannian ht).toSmoothMetric fun x => f (t,x))

/-- The defect `|n - 1|` on the leaves. -/
def defectLength (t : ℝ) (_ : t ∈ Icc 0 s) (x : X) : ℝ := |B.n (t,x) - 1|

/-- The observer length of `𝐃k`, where `k` is extended by zero in the normal slots. -/
def ambientSecond (t : ℝ) (_ : t ∈ Icc 0 s) (x : X) : ℝ := ambientLength B.product (t,x)

/-- The length of the array `Ta = (T(a(e_i)))` for `a = d log n`. -/
def rateLength (t : ℝ) (_ : t ∈ Icc 0 s) (x : X) : ℝ := len B.rateArray (t,x)

/-- The sum of the leaf norms in `st:a20-reference-lapse:critical` at time t, in the displayed
order. An intersection of two spaces has the sum of the two norms. The covariant derivative of the
form `a = d log n` is the Hessian of `log n`. -/
def criticalSlice (t : ℝ) : ℝ≥0∞ :=
  let n := B.n
  let Tn := B.dT B.n
  let l := fun z => Real.log (B.n z)
  sliceSup B.defectLength t + B.sliceNorm (B.gradientLength n) 2 t +
    sliceSup (B.gradientLength n) t +
    (B.sliceNorm (B.hessianLength n) 2 t + B.sliceNorm (B.hessianLength n) 3 t) +
    (B.sliceNorm (B.gradientLength Tn) 2 t + B.sliceNorm (B.gradientLength Tn) 3 t) +
    B.sliceNorm (B.thirdLength n) (3/2) t + B.sliceNorm (B.hessianLength Tn) (3/2) t +
    B.sliceNorm B.ambientSecond 2 t +
    (B.sliceNorm (B.hessianLength l) 2 t + B.sliceNorm (B.hessianLength l) 3 t) +
    (B.sliceNorm B.rateLength 2 t + B.sliceNorm B.rateLength 3 t)

/-- The sum of the norms in `st:a20-reference-lapse:critical` over the interval `[0,r]`. The two
full product norms are ordinary suprema, the other norms are essential suprema in time. -/
def criticalMixed (r : ℝ) : ℝ≥0∞ :=
  let n := B.n
  let Tn := B.dT B.n
  let l := fun z => Real.log (B.n z)
  (⨆ t ∈ Icc 0 r, sliceSup B.defectLength t) +
    essentialTime r (B.sliceNorm (B.gradientLength n) 2) +
    (⨆ t ∈ Icc 0 r, sliceSup (B.gradientLength n) t) +
    essentialTime r (fun t => B.sliceNorm (B.hessianLength n) 2 t +
      B.sliceNorm (B.hessianLength n) 3 t) +
    essentialTime r (fun t => B.sliceNorm (B.gradientLength Tn) 2 t +
      B.sliceNorm (B.gradientLength Tn) 3 t) +
    essentialTime r (B.sliceNorm (B.thirdLength n) (3/2)) +
    essentialTime r (B.sliceNorm (B.hessianLength Tn) (3/2)) +
    essentialTime r (B.sliceNorm B.ambientSecond 2) +
    essentialTime r (fun t => B.sliceNorm (B.hessianLength l) 2 t +
      B.sliceNorm (B.hessianLength l) 3 t) +
    essentialTime r (fun t => B.sliceNorm B.rateLength 2 t + B.sliceNorm B.rateLength 3 t)

end Norms

/-- The separate leaf bounds of `st:a20-reference-lapse:critical` with a common size a. -/
structure CriticalLeaf (t : ℝ) (a : ℝ≥0∞) : Prop where
  defect : sliceSup B.defectLength t ≤ a
  gradient_two : B.sliceNorm (B.gradientLength B.n) 2 t ≤ a
  gradient_sup : sliceSup (B.gradientLength B.n) t ≤ a
  hessian_two : B.sliceNorm (B.hessianLength B.n) 2 t ≤ a
  hessian_three : B.sliceNorm (B.hessianLength B.n) 3 t ≤ a
  rate_two : B.sliceNorm (B.gradientLength (B.dT B.n)) 2 t ≤ a
  rate_three : B.sliceNorm (B.gradientLength (B.dT B.n)) 3 t ≤ a
  third : B.sliceNorm (B.thirdLength B.n) (3/2) t ≤ a
  rate_hessian : B.sliceNorm (B.hessianLength (B.dT B.n)) (3/2) t ≤ a
  ambient : B.sliceNorm B.ambientSecond 2 t ≤ a
  log_two : B.sliceNorm (B.hessianLength fun z => Real.log (B.n z)) 2 t ≤ a
  log_three : B.sliceNorm (B.hessianLength fun z => Real.log (B.n z)) 3 t ≤ a
  temporal_two : B.sliceNorm B.rateLength 2 t ≤ a
  temporal_three : B.sliceNorm B.rateLength 3 t ≤ a

theorem sliceNorm_eq (ht : t ∈ Icc 0 s) (F : ∀ t, t ∈ Icc 0 s → X → ℝ) (p : ℝ≥0∞) :
    B.sliceNorm F p t = eLpNorm (F t ht) p (volumeMeasure (B.leaf_riemannian ht)) := iSup_pos ht

theorem sliceSup_le_iff (ht : t ∈ Icc 0 s) (F : ∀ t, t ∈ Icc 0 s → X → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    sliceSup F t ≤ ENNReal.ofReal a ↔ ∀ x, F t ht x ≤ a := by
  rw [sliceSup,iSup_pos ht,iSup_le_iff]
  exact forall_congr' fun x => ENNReal.ofReal_le_ofReal_iff ha

/-- A bound of the sum on a leaf bounds each of its terms. -/
theorem critical_parts {a : ℝ≥0∞} (h : B.criticalSlice t ≤ a) : B.CriticalLeaf t a := by
  obtain ⟨h,h₁⟩ := split_le h
  obtain ⟨h,h₂⟩ := split_le h
  obtain ⟨h,h₃⟩ := split_le h
  obtain ⟨h,h₄⟩ := split_le h
  obtain ⟨h,h₅⟩ := split_le h
  obtain ⟨h,h₆⟩ := split_le h
  obtain ⟨h,h₇⟩ := split_le h
  obtain ⟨h,h₈⟩ := split_le h
  obtain ⟨h₁₀,h₉⟩ := split_le h
  exact ⟨h₁₀,h₉,h₈,(split_le h₇).1,(split_le h₇).2,(split_le h₆).1,(split_le h₆).2,h₅,h₄,h₃,
    (split_le h₂).1,(split_le h₂).2,(split_le h₁).1,(split_le h₁).2⟩

variable {B}

private theorem sum_eq {a : ℝ} : ENNReal.ofReal a + ENNReal.ofReal a +
    ENNReal.ofReal a + (ENNReal.ofReal a + ENNReal.ofReal a) +
      (ENNReal.ofReal a + ENNReal.ofReal a) + ENNReal.ofReal a + ENNReal.ofReal a +
        ENNReal.ofReal a + (ENNReal.ofReal a + ENNReal.ofReal a) +
          (ENNReal.ofReal a + ENNReal.ofReal a) = ENNReal.ofReal (14*a) := by
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  ring

/-- Fourteen equal bounds give the sum on a leaf. -/
theorem CriticalLeaf.slice {a : ℝ} (h : B.CriticalLeaf t (ENNReal.ofReal a)) :
    B.criticalSlice t ≤ ENNReal.ofReal (14*a) := by
  rw [← sum_eq]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add h.defect h.gradient_two) h.gradient_sup)
      (add_le_add h.hessian_two h.hessian_three)) (add_le_add h.rate_two h.rate_three)) h.third)
        h.rate_hessian) h.ambient) (add_le_add h.log_two h.log_three))
          (add_le_add h.temporal_two h.temporal_three)

theorem essentialTime_le {φ : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ t ∈ Icc 0 r, φ t ≤ c) :
    essentialTime r φ ≤ c := by
  rw [essentialTime,eLpNorm_exponent_top]
  exact essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun t ht => h t ht)

/-- Fourteen equal bounds on the leaves give the sum of the mixed norms. -/
theorem critical_mixed {a : ℝ}
    (h : ∀ t ∈ Icc 0 r, B.CriticalLeaf t (ENNReal.ofReal a)) :
    B.criticalMixed r ≤ ENNReal.ofReal (14*a) := by
  rw [← sum_eq]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (iSup₂_le fun t ht => (h t ht).defect)
      (essentialTime_le fun t ht => (h t ht).gradient_two))
        (iSup₂_le fun t ht => (h t ht).gradient_sup))
      (essentialTime_le fun t ht => add_le_add (h t ht).hessian_two (h t ht).hessian_three))
      (essentialTime_le fun t ht => add_le_add (h t ht).rate_two (h t ht).rate_three))
      (essentialTime_le fun t ht => (h t ht).third))
      (essentialTime_le fun t ht => (h t ht).rate_hessian))
      (essentialTime_le fun t ht => (h t ht).ambient))
      (essentialTime_le fun t ht => add_le_add (h t ht).log_two (h t ht).log_three))
      (essentialTime_le fun t ht => add_le_add (h t ht).temporal_two (h t ht).temporal_three)

end Framed

/-- **Theorem** `st:a20-reference-lapse:critical`. The thresholds, the constants, the admissible
family and its tolerances depend only on `K₀` and `R_* = 2^j`. The size of the data is `m = Mε` and
the distortion is at most `d ≤ d₀`. The leaf sum holds at every time of the closed interval, and the
sum of the mixed norms on every interval `[0,r]`, in particular for `r = s`. -/
theorem critical_lapse {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (j : ℕ) :
    ∃ (d₀ m₀ C Kₗ : ℝ) (N : ℝ → ℝ) (γ β : ℝ), 0 < d₀ ∧ 0 < m₀ ∧ 1 ≤ C ∧ 1 ≤ Kₗ ∧
      Tolerances N γ β ∧
    ∀ {s m : ℝ} (D : NormalData s m) (ε M d : ℝ), ε ∈ Ioc (0:ℝ) 1 → 1 ≤ M → m = M*ε → m ≤ m₀ →
      d ∈ Icc 0 d₀ → (∀ t ∈ Icc 0 s, Tendsto (fun x => D.n (t,x)) (cocompact X) (𝓝 1)) →
      D.EnergyPath → D.initialError ≤ ENNReal.ofReal (K₀*ε) → D.distortion ≤ ENNReal.ofReal d →
        (∀ {t : ℝ} (ht : t ∈ Icc 0 s), HessianData cartesian (D.leafBasis ht)
          (D.leaf_riemannian ht) (max 2 (2^j)) Kₗ γ β) ∧
        (∀ z ∈ slab s, 1/2 ≤ D.n z ∧ D.n z ≤ 1) ∧ (∀ z ∈ slab s, |1 - D.n z| ≤ C*m^2) ∧
        (∀ t ∈ Icc 0 s, D.criticalSlice t ≤ ENNReal.ofReal (C*m)) ∧
        ∀ r ∈ Ioc 0 s, D.criticalMixed r ≤ ENNReal.ofReal (C*m) := by
  obtain ⟨γ,β,hT⟩ := numerical_tolerances
  set γ' := min γ (chartTolerance/2) with hγ'
  have hγ₀ : 0 < γ' := lt_min hT.first.1 (half_pos chartTolerance_pos)
  have hγ₁ : γ' ∈ Ioo (0:ℝ) (1/10) := ⟨hγ₀,(min_le_left _ _).trans_lt hT.first.2⟩
  have hγ₂ : 2*γ' ≤ chartTolerance := by linarith [min_le_right γ (chartTolerance/2)]
  obtain ⟨L,hL,budget⟩ := vacuum_budget
  obtain ⟨b,hb,C₁,hC₁,low⟩ := lapse_time_low hL
  have hR : (1:ℝ) ≤ max 2 (2^j) := one_le_two.trans (le_max_left _ _)
  have hK : 1 ≤ 4*L := by linarith
  have hA : 1 ≤ 5*(L+C₁) := by linarith
  obtain ⟨C₂,hC₂,spatial⟩ := spatial_lapse_hessians hA hR hK
  obtain ⟨C₃,hC₃,time⟩ := time_lapse_hessian hA hR hK
  obtain ⟨C₄,hC₄,acceleration⟩ := acceleration_bounds (show 1 ≤ 6*(L+C₁) + C₂ by linarith)
  set C₀ := C₁ + C₂ + C₃ + C₄ with hC₀
  refine ⟨timeTolerance γ',min (min 1 b) (initialTolerance K₀ γ'),14*C₀,4*L,_,γ,β,
    timeTolerance_pos hγ₁,lt_min (lt_min one_pos hb) (initialTolerance_pos hK₀ hγ₀),by linarith,
    hK,hT,fun {s m} D ε M d hε hM he hm hd hl hp hi hD => ?_⟩
  have hm₀ := D.size.le
  have hm₁ : m ≤ 1 := hm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hm₂ : m ≤ b := hm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm₃ : m ≤ initialTolerance K₀ γ' := hm.trans (min_le_right _ _)
  have hεm : ε ≤ m := he ▸ le_mul_of_one_le_left hε.1.le hM
  have hi' : D.initialError ≤ ENNReal.ofReal (K₀*m) := hi.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hεm (zero_le_one.trans hK₀)))
  have hD' : D.distortion ≤ ENNReal.ofReal (timeTolerance γ') :=
    hD.trans (ENNReal.ofReal_le_ofReal hd.2)
  have chart {t : ℝ} (ht : t ∈ Icc 0 s) := D.leaf_comparison hK₀ hγ₁ hm₃ hi' hD' ht
  have vac {t : ℝ} (ht : t ∈ Icc 0 s) : D.budget ht ≤ ENNReal.ofReal (L*m) :=
    budget D hm₁ (fun r hr => (chart hr).1) ht
  have data {t : ℝ} (ht : t ∈ Icc 0 s) : HessianData cartesian (D.leafBasis ht)
      (D.leaf_riemannian ht) (max 2 (2^j)) (4*L) γ β :=
    D.hessian_data hR hL hT.first hT.second hm₁ ht (chart ht).1
      ((chart ht).2.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) (D.budget_parts (vac ht))
  have near {t : ℝ} (ht : t ∈ Icc 0 s) : D.Near t :=
    D.near_of_inverse ht (chart ht).1 hγ₂ hγ₀.le (le_self_add.trans (chart ht).2)
  have lower {t : ℝ} (ht : t ∈ Icc 0 s) := low D hm₂ hp ht (chart ht).1 (near ht) (hl t ht)
    (le_trans (((((((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add).trans
      le_self_add).trans le_self_add).trans le_self_add)) (vac ht))
  have hsq : m^2 ≤ m := pow_le_of_le_one hm₀ hm₁ two_ne_zero
  have c₁ : C₁*m ≤ C₀*m := mul_le_mul_of_nonneg_right (by linarith) hm₀
  have c₂ : C₂*m ≤ C₀*m := mul_le_mul_of_nonneg_right (by linarith) hm₀
  have c₃ : C₃*m ≤ C₀*m := mul_le_mul_of_nonneg_right (by linarith) hm₀
  have c₄ : C₄*m ≤ C₀*m := mul_le_mul_of_nonneg_right (by linarith) hm₀
  have a₀ : 0 ≤ C₀*m := mul_nonneg (by linarith) hm₀
  have a₁ : 0 ≤ C₁*m := mul_nonneg (by linarith) hm₀
  have a₂ : 0 ≤ C₂*m := mul_nonneg (by linarith) hm₀
  have aL : 0 ≤ L*m := mul_nonneg (by linarith) hm₀
  have leaf {t : ℝ} (ht : t ∈ Icc 0 s) : D.CriticalLeaf t (ENNReal.ofReal (C₀*m)) := by
    obtain ⟨hr,hq,h⟩ := lower ht
    have V := D.budget_parts (vac ht)
    obtain ⟨h,l₇⟩ := split_le h
    obtain ⟨h,l₆⟩ := split_le h
    obtain ⟨h,l₅⟩ := split_le h
    obtain ⟨h,l₄⟩ := split_le h
    obtain ⟨h,l₃⟩ := split_le h
    obtain ⟨l₁,l₂⟩ := split_le h
    have dn (p : ℝ≥0∞) (hp : 2 ≤ p) := (le_iSup₂ (f := fun (p : ℝ≥0∞) (_ : 2 ≤ p) =>
      eLpNorm ((D.leaf_riemannian ht).differentialNorm fun x => D.n (t,x)) p
        (volumeMeasure (D.leaf_riemannian ht))) p hp).trans l₇
    have sp := spatial _ γ β hT D hm₁ ht cartesian (data ht) (fun x => (hr x).2)
      ((add_le_ofReal (by positivity) aL (add_le_ofReal (by positivity) aL (add_le_ofReal
        (by positivity) aL (add_le_ofReal (by positivity) aL (add_le_ofReal (by positivity) a₁
          (add_le_ofReal a₁ a₁ (dn 3 (by norm_num)) (dn 6 (by norm_num))) l₁) V.second_six)
            V.d_second) V.pairs_six) V.d_pairs).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    have ti := time _ γ β hT D hm₁ ht cartesian (data ht) hr
      ((add_le_ofReal (by positivity) a₁ (add_le_ofReal (by positivity) a₁ (add_le_ofReal
        (by positivity) a₁ (add_le_ofReal (by positivity) a₁ (add_le_ofReal (by positivity) a₁
          (add_le_ofReal (by positivity) aL (add_le_ofReal aL aL V.second_three V.second_six)
            V.ricci) l₁) (dn 4 (by norm_num))) (dn 6 (by norm_num))) l₃) l₄).trans
              (ENNReal.ofReal_le_ofReal (by linarith)))
    obtain ⟨s₁,s₂⟩ := split_le sp
    have ac := acceleration D hm₁ ht hr
      ((add_le_ofReal (by positivity) aL (add_le_ofReal (by positivity) aL (add_le_ofReal
        (by positivity) aL (add_le_ofReal (by positivity) aL (add_le_ofReal (by positivity) a₁
          (add_le_ofReal (by positivity) a₁ (add_le_ofReal (by positivity) a₂ (add_le_ofReal
            (by positivity) a₁ (add_le_ofReal (by positivity) a₁ (add_le_ofReal a₁ a₁
              (dn 4 (by norm_num)) (dn 6 (by norm_num))) (dn ⊤ le_top)) l₁) s₁) l₅) l₆)
                V.second_two) V.second_three) V.temporal_four) V.temporal_six).trans
                  (ENNReal.ofReal_le_ofReal (by linarith)))
    obtain ⟨ac,k₄⟩ := split_le ac
    obtain ⟨ac,k₃⟩ := split_le ac
    obtain ⟨k₁,k₂⟩ := split_le ac
    have e₁ := ENNReal.ofReal_le_ofReal c₁
    have e₂ := ENNReal.ofReal_le_ofReal c₂
    have e₃ := ENNReal.ofReal_le_ofReal c₃
    have e₄ := ENNReal.ofReal_le_ofReal c₄
    haveI : (volumeMeasure (D.leaf_riemannian ht)).IsOpenPosMeasure :=
      ((D.leaf_riemannian ht).open_volume (EuclideanSpace.basisFun (Fin 3) ℝ)).2
    have hc : Continuous ((D.leaf_riemannian ht).differentialNorm fun x => D.n (t,x)) :=
      (D.leaf_riemannian ht).continuous_differentialNorm ((contMDiff_iff_contDiff.mpr
        (Framed.slice_smooth D.lapse_smooth ht)).of_le (by simp))
    refine ⟨(Framed.sliceSup_le_iff ht _ a₀).mpr fun x => ?_,(D.sliceNorm_eq ht _ _).trans_le
        ((dn 2 le_rfl).trans e₁),(Framed.sliceSup_le_iff ht _ a₀).mpr fun x => ?_,
      (D.sliceNorm_eq ht _ _).trans_le (l₁.trans e₁),(D.sliceNorm_eq ht _ _).trans_le (s₁.trans e₂),
      (D.sliceNorm_eq ht _ _).trans_le (l₅.trans e₁),(D.sliceNorm_eq ht _ _).trans_le (l₆.trans e₁),
      (D.sliceNorm_eq ht _ _).trans_le (s₂.trans e₂),(D.sliceNorm_eq ht _ _).trans_le (ti.trans e₃),
      (D.sliceNorm_eq ht _ _).trans_le (l₂.trans e₁),(D.sliceNorm_eq ht _ _).trans_le (k₁.trans e₄),
      (D.sliceNorm_eq ht _ _).trans_le (k₂.trans e₄),?_,?_⟩
    · have h₁ : |D.n (t,x) - 1| = |1 - D.n (t,x)| := abs_sub_comm _ _
      exact h₁.trans_le ((hq x).trans ((mul_le_mul_of_nonneg_left hsq (by linarith)).trans c₁))
    · exact (le_abs_self _).trans ((sup_everywhere hc a₁ (dn ⊤ le_top) x).trans c₁)
    · exact (D.sliceNorm_eq ht _ _).trans_le ((D.leafNorm_eq ht _).symm.trans_le (k₃.trans e₄))
    · exact (D.sliceNorm_eq ht _ _).trans_le ((D.leafNorm_eq ht _).symm.trans_le (k₄.trans e₄))
  refine ⟨data,fun z hz => (lower hz.1).1 z.2,fun z hz => ((lower hz.1).2.1 z.2).trans ?_,
    fun t ht => ?_,fun r hr => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg m)
  · rw [mul_assoc]
    exact (leaf ht).slice
  · rw [mul_assoc]
    exact Framed.critical_mixed fun t ht => leaf ⟨ht.1,ht.2.trans hr.2⟩

end Curvature.Optical.Lapse
