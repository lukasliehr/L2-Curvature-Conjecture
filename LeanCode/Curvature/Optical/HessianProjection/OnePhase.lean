import Curvature.Measure.Coarea.NullFrame
import Curvature.Measure.Coarea.NullTransport.Derivative
import Curvature.Optical.AngularGeometry.Jet
import Curvature.Optical.HessianProjection.Projection
import Curvature.Optical.ShortNull.Ambient

/-!
# The fields of one optical phase

Definition `st:A-exact:notation`, the fields of one phase. A phase on a temporal slab with a smooth
clock is a `NullSetting`, and the sign `T(u) = |∇u| > 0` is its predicate `Optical`. The metric, the
frame and the first derivatives at a point form a `Jet`, whose coefficients `k, χ, η, Θ, κ, δ, v, U,
d` are those of the definition, extended by the screen projection. The torsion `ζ` of the jet is
half the pairing of `D_{T-N}L`. The slice connection is the part of the ambient derivative that is
orthogonal to `T`, and on a slice it is the Levi-Civita connection of the induced metric.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.HessianProjection

open AngularGeometry (Jet)
open InducedConnection (projection projection_pair)
open Coarea (NullSetting sliceGradient)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t u : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := V) I g J t P j u)

local notation "S" => 𝓘(ℝ,V)

/-- The metric, the frame `T, N`, the derivatives of `T, L` and the differentials of `log n, log b`
at a point of the slab. -/
def jet (p : M) : Jet E where
  g := g p
  T := h.T p
  N := h.N p
  DT := h.der h.T p
  DL := h.der h.L p
  dn := mvfderiv I (fun q => Real.log (h.n q)) p
  db := mvfderiv I (fun q => Real.log (h.b q)) p

theorem jet_L (p : M) : (jet h p).L = h.L p := rfl

/-- The time normal has constant length. -/
theorem normal_length (p : M) (X : TangentSpace I p) : g p (h.der h.T p X) (h.T p) = 0 := by
  have hd := h.metric.toSmoothMetric.pair_deriv h.smooth_T h.smooth_T p X
  have h₀ : (fun q => g q (h.T q) (h.T q)) = fun _ => (-1:ℝ) := funext h.T_unit
  rw [h₀,mvfderiv_const,zero_apply,h.metric.symm p (h.T p)] at hd
  change (0:ℝ) = g p (h.der h.T p X) (h.T p) + g p (h.der h.T p X) (h.T p) at hd
  linarith

theorem generator_time (p : M) (X : TangentSpace I p) :
    g p (h.der h.L p X) (h.T p) = -g p (h.der h.T p X) (h.N p) := by
  have hd := h.metric.toSmoothMetric.pair_deriv h.smooth_L h.smooth_T p X
  have h₀ : (fun q => g q (h.L q) (h.T q)) = fun _ => (-1:ℝ) := funext h.L_T
  rw [h₀,mvfderiv_const,zero_apply,h.metric.symm p (h.L p)] at hd
  change (0:ℝ) = g p (h.der h.L p X) (h.T p) + g p (h.der h.T p X) (h.T p + h.N p) at hd
  rw [map_add,normal_length,zero_add] at hd
  linarith

/-- The Hessian of the clock is symmetric. -/
theorem time_symm (p : M) (X Y : TangentSpace I p) :
    g p (h.der h.T p X) Y - mvfderiv I (fun q => Real.log (h.n q)) p X * g p (h.T p) Y =
      g p (h.der h.T p Y) X - mvfderiv I (fun q => Real.log (h.n q)) p Y * g p (h.T p) X := by
  have key (X Y : TangentSpace I p) : g p (h.der h.T p X) Y -
      mvfderiv I (fun q => Real.log (h.n q)) p X * g p (h.T p) Y =
        -(h.n p * g p (h.der (gradient I g t) p X) Y) := by
    have hd := Coarea.connection_smul h.metric.toSmoothMetric (Coarea.smooth_neg_scalar h.smooth_n)
      (Coarea.smooth_gradient h.metric.toSmoothMetric h.smooth_t) p X
    have hb : mvfderiv I (-h.n) p X = -(mvfderiv I h.n p X) := by
      rw [mvfderiv_neg]
      rfl
    have he : h.der h.T p X = -(mvfderiv I h.n p X) • gradient I g t p -
        h.n p • h.der (gradient I g t) p X := by
      refine Eq.trans hd ?_
      rw [hb,Pi.neg_apply,neg_smul (h.n p),← sub_eq_add_neg]
    have hT : g p (h.T p) Y = -h.n p * g p (gradient I g t p) Y := by
      rw [h.T_pair,h.metric.toSmoothMetric.gradient_pairing]
    have hn := (h.n_pos p).ne'
    rw [he,hT,h.smooth_n.log_deriv p (h.n_pos p),map_sub,sub_apply,map_smul,smul_apply,
      map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  rw [key,key]
  exact congrArg (fun a => -(h.n p * a))
    (Coarea.symmetric_gradient h.metric.toSmoothMetric h.smooth_t p X Y)

/-- The Hessian of the phase is symmetric. -/
theorem optical_symm (ho : h.Optical) (p : M) (X Y : TangentSpace I p) :
    g p (h.der h.L p X) Y - mvfderiv I (fun q => Real.log (h.b q)) p X * g p (h.L p) Y =
      g p (h.der h.L p Y) X - mvfderiv I (fun q => Real.log (h.b q)) p Y * g p (h.L p) X := by
  have key (X Y : TangentSpace I p) : g p (h.der h.L p X) Y -
      mvfderiv I (fun q => Real.log (h.b q)) p X * g p (h.L p) Y =
        -(h.b p * g p (h.der (gradient I g u) p X) Y) := by
    have hb := (h.b_pos p).ne'
    rw [h.derivative_L ho,h.L_gradient ho,h.smooth_b.log_deriv p (h.b_pos p),map_sub,sub_apply,
      map_smul,smul_apply,map_smul,smul_apply,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
      smul_eq_mul]
    field_simp
    ring
  rw [key,key]
  exact congrArg (fun a => -(h.b p * a))
    (Coarea.symmetric_gradient h.metric.toSmoothMetric h.smooth_u p X Y)

/-- The jet of an optical phase satisfies the laws that give all frame identities. -/
theorem jet_laws (ho : h.Optical) (p : M) : (jet h p).Laws where
  symm := h.metric.symm p
  invertible := h.metric.toSmoothMetric.invertible p
  TT := h.T_unit p
  NN := h.N_unit p
  TN := h.N_perp p
  DT_T := normal_length h p
  DL_L := h.derivative_null p
  DL_T := generator_time h p
  time := time_symm h p
  optical := optical_symm h ho p

/-! ### The slice connection and gradient -/

omit [FiniteDimensional ℝ E] in
theorem field_differentiable [FiniteDimensional ℝ E] {Y : ∀ q : M, TangentSpace I q}
    (hY : SmoothField I Y) (p : M) : MDifferentiableAt I I.tangent (T% Y) p :=
  (ShortNull.contMDiff_field hY p).mdifferentiableAt (by simp)

/-- The slice connection on spatial fields, `∇_XY = D_XY + g(D_XY,T)T`. -/
def nabla (Y : ∀ q : M, TangentSpace I q) (p : M) (X : TangentSpace I p) : TangentSpace I p :=
  h.der Y p X + g p (h.der Y p X) (h.T p) • h.T p

/-- `T(f)T + grad f` is tangent to the slices. -/
theorem gradient_spatial (f : M → ℝ) (p : M) : g p (h.T p) (sliceGradient I g t f p) = 0 := by
  rw [sliceGradient,map_add,map_smul,h.metric.symm,h.metric.toSmoothMetric.gradient_pairing,
    show g p (h.T p) (normal I g t p) = -1 from h.T_unit p,smul_eq_mul,mul_neg_one]
  exact add_neg_cancel _

include h in
theorem gradient_pair (f : M → ℝ) {p : M} {X : TangentSpace I p} (hX : mvfderiv I t p X = 0) :
    g p (sliceGradient I g t f p) X = mvfderiv I f p X := by
  rw [sliceGradient,map_add,add_apply,map_smul,smul_apply,
    show g p (normal I g t p) X = 0 from (h.T_perp_iff p X).mpr hX,smul_zero,add_zero,
    h.metric.toSmoothMetric.gradient_pairing]

section Slices
variable [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] {r : J} {x : P r}

/-- The projection to a slice removes the part along `T`. -/
theorem slice_projection (Z : TangentSpace I (j r x)) :
    mfderiv S I (j r) x (projection (h.toTemporalSlab.slice_metric r).toSmoothMetric x Z) =
      Z + g (j r x) Z (h.T (j r x)) • h.T (j r x) := by
  have hw : Z + g (j r x) Z (h.T (j r x)) • h.T (j r x) ∈
      LinearMap.ker (mvfderiv I t (j r x)).toLinearMap := by
    refine (h.T_perp_iff _ _).mp ?_
    rw [map_add,map_smul,h.T_unit,h.metric.symm,smul_eq_mul,mul_neg_one,add_neg_cancel]
  rw [← h.toTemporalSlab.tangent_eq_ker r x] at hw
  obtain ⟨w,hw⟩ := hw
  have he : projection (h.toTemporalSlab.slice_metric r).toSmoothMetric x Z = w := by
    refine (h.toTemporalSlab.slice_metric r).toSmoothMetric.nondegenerate x
      (ContinuousLinearMap.ext fun y => ?_)
    rw [projection_pair,inducedField_apply]
    change _ = g (j r x) ((mfderiv S I (j r) x).toLinearMap w) _
    rw [hw,map_add,add_apply,map_smul,smul_apply,
      (h.T_perp_iff _ _).mpr (h.toTemporalSlab.dt_slice r x y),smul_zero,add_zero]
  rw [he]
  exact hw

/-- On a slice the connection is the Levi-Civita connection of the induced metric. -/
theorem nabla_slice {Y : ∀ y : P r, TangentSpace S y} {Z : ∀ q : M, TangentSpace I q}
    (hY : MDifferentiableAt S (𝓘(ℝ,V)).tangent (T% Y) x)
    (hZ : MDifferentiableAt I I.tangent (T% Z) (j r x))
    (hYZ : ∀ᶠ y in 𝓝 x, Z (j r y) = mfderiv S I (j r) y (Y y)) (v : TangentSpace S x) :
    mfderiv S I (j r) x
        ((h.toTemporalSlab.slice_metric r).toSmoothMetric.vectorDerivative Y x v) =
      nabla h Z (j r x) (mfderiv S I (j r) x v) := by
  rw [← projected_extension (h.toTemporalSlab.slice_metric r).toSmoothMetric
    h.metric.toSmoothMetric (h.smooth r) (chartExtensions_of_smooth (h.smooth r)) hY hZ hYZ v,
    slice_projection]
  rfl

include h in
/-- On a slice the gradient is the gradient of the induced metric. -/
theorem slice_gradient {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f (j r x)) :
    mfderiv S I (j r) x (gradient S (inducedField S I (j r) g) (f ∘ j r) x) =
      sliceGradient I g t f (j r x) := by
  have hw : sliceGradient I g t f (j r x) ∈ LinearMap.ker (mvfderiv I t (j r x)).toLinearMap :=
    (h.T_perp_iff _ _).mp (gradient_spatial h f _)
  rw [← h.toTemporalSlab.tangent_eq_ker r x] at hw
  obtain ⟨w,hw⟩ := hw
  have he : w = gradient S (inducedField S I (j r) g) (f ∘ j r) x := by
    refine (h.toTemporalSlab.slice_metric r).toSmoothMetric.gradient_unique _ _ fun y => ?_
    rw [inducedField_apply]
    change g (j r x) ((mfderiv S I (j r) x).toLinearMap w) _ = _
    rw [hw,gradient_pair h f (h.toTemporalSlab.dt_slice r x y)]
    exact (mfderiv_comp_apply x hf ((h.smooth r).mdifferentiable (by simp) x) y).symm
  rw [← he]
  exact hw

/-- Raising an index with the slice metric agrees with raising it with the spacetime metric for
covectors that vanish on `T`. -/
theorem slice_sharp {a : TangentSpace I (j r x) →L[ℝ] ℝ} (ha : a (h.T (j r x)) = 0) (ho : h.Optical)
    {w : TangentSpace S x} (hw : ∀ y : TangentSpace S x,
      inducedField S I (j r) g x w y = a (mfderiv S I (j r) x y)) :
    mfderiv S I (j r) x w = (jet h (j r x)).sharp a := by
  have hl := jet_laws h ho (j r x)
  refine hl.ext fun (Z : TangentSpace I (j r x)) => ?_
  rw [hl.sharp_pair]
  have hz : Z + g (j r x) Z (h.T (j r x)) • h.T (j r x) ∈
      LinearMap.ker (mvfderiv I t (j r x)).toLinearMap := by
    refine (h.T_perp_iff _ _).mp ?_
    rw [map_add,map_smul,h.T_unit,h.metric.symm,smul_eq_mul,mul_neg_one,add_neg_cancel]
  rw [← h.toTemporalSlab.tangent_eq_ker r x] at hz
  obtain ⟨y,hy⟩ := hz
  have h₁ : a (Z + g (j r x) Z (h.T (j r x)) • h.T (j r x)) = a Z := by
    rw [map_add,map_smul,ha,smul_zero,add_zero]
  have h₂ : g (j r x) (mfderiv S I (j r) x w) (Z + g (j r x) Z (h.T (j r x)) • h.T (j r x)) =
      g (j r x) (mfderiv S I (j r) x w) Z := by
    rw [map_add,map_smul,h.metric.symm _ (mfderiv S I (j r) x w) (h.T _),
      (h.T_perp_iff _ _).mpr (h.toTemporalSlab.dt_slice r x w),smul_zero,add_zero]
  have h₃ := hw y
  rw [inducedField_apply] at h₃
  change g (j r x) (mfderiv S I (j r) x w) Z = a Z
  rw [← h₁,← h₂,← hy]
  exact h₃

end Slices

/-! ### The formulas of the definition -/

/-- `α = ∇_NN`. -/
def alpha (p : M) : TangentSpace I p := nabla h h.N p (h.N p)

/-- `v_Σ = ∇ log n`. -/
def lapseGradient (p : M) : TangentSpace I p := sliceGradient I g t (fun q => Real.log (h.n q)) p

/-- A nonnegative uniform bound for the length of `v_Σ`. -/
def LapseBound (η : ℝ) : Prop :=
  0 ≤ η ∧ ∀ p, √(g p (lapseGradient h p) (lapseGradient h p)) ≤ η

variable (p : M)

theorem lapse_normal : g p (h.T p) (lapseGradient h p) = 0 := gradient_spatial h _ p

theorem lapse_pair {X : TangentSpace I p} (hX : mvfderiv I t p X = 0) :
    g p (lapseGradient h p) X = (jet h p).dn X := gradient_pair h _ hX

/-- The projection of the jet is the orthogonal projection onto the screen `N^⊥` in the slice,
extended by zero on `T`. -/
theorem projection_eq (X : TangentSpace I p) : (h.screen p).proj X = (jet h p).proj X := by
  rw [(h.screen_valid p).proj_formula]
  rfl

theorem derivative_normal (X : TangentSpace I p) :
    h.der h.N p X = h.der h.L p X - h.der h.T p X := by
  have hs := Current.tangent_add h.metric.toSmoothMetric (field_differentiable h.smooth_T p)
    (field_differentiable h.smooth_N p) X
  exact eq_sub_of_add_eq' hs.symm

variable (ho : h.Optical)
include ho

omit [IsManifold I ∞ M] in
/-- `b = 1/T(u)`, `N = -b∇u` and `L = T+N`. -/
theorem one_phase : h.b p = (mvfderiv I u p (h.T p))⁻¹ ∧
    h.N p = -h.b p • sliceGradient I g t u p ∧ h.L p = h.T p + h.N p :=
  ⟨h.optical_b ho p,rfl,rfl⟩

omit ho in
/-- `χ(X,Y) = g(D_XL,Y)` on the screen. -/
theorem chi_screen {X Y : TangentSpace I p} (hX : X ∈ (h.screen p).plane)
    (hY : Y ∈ (h.screen p).plane) : (jet h p).chi X Y = g p (h.der h.L p X) Y := by
  have h₁ : (jet h p).proj X = X := (projection_eq h p X).symm.trans ((h.screen p).proj_eq hX)
  have h₂ : (jet h p).proj Y = Y := (projection_eq h p Y).symm.trans ((h.screen p).proj_eq hY)
  rw [Jet.chi_apply,h₁,h₂]
  rfl

/-- `ζ(X) = ½ g(D_{T-N}L,X)` on the screen, extended by the projection. -/
theorem zeta_eq (X : TangentSpace I p) : (jet h p).zeta X =
    1 / 2 * g p (h.der h.L p (h.T p - h.N p)) ((jet h p).proj X) := by
  have hl := jet_laws h ho p
  have h₁ := congrArg (fun Z => (jet h p).g Z ((jet h p).proj X)) hl.incoming
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hl.L_pair,hl.sharp_pair,
    hl.zeta_proj] at h₁
  have h₂ : g p (h.der h.L p (h.T p - h.N p)) ((jet h p).proj X) = 2 * (jet h p).zeta X := by
    refine Eq.trans h₁ ?_
    ring
  rw [h₂]
  ring

/-- `ζ^♯` is the vector of the screen that represents `ζ` in the screen metric. -/
theorem zeta_sharp : (jet h p).sharp (jet h p).zeta ∈ (h.screen p).plane ∧
    ∀ Y : TangentSpace I p, g p ((jet h p).sharp (jet h p).zeta) Y = (jet h p).zeta Y := by
  have hl := jet_laws h ho p
  refine ⟨?_,hl.sharp_pair _⟩
  have he : (h.screen p).proj ((jet h p).sharp (jet h p).zeta) =
      (jet h p).sharp (jet h p).zeta :=
    (projection_eq h p _).trans (hl.sharp_proj hl.zeta_proj)
  rw [← he]
  exact (h.screen_valid p).proj_mem _

omit ho in
/-- `τ` is the trace of `χ` over the screen. -/
theorem tau_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Basis ι ℝ (h.screen p).plane}
    (he : Observer.OrthoFrame (h.screen p).gamma e) :
    h.tau p = ∑ i, (jet h p).chi (e i : TangentSpace I p) (e i : TangentSpace I p) := by
  rw [h.tau_sum p he]
  exact Finset.sum_congr rfl fun i _ => (chi_screen h p (e i).property (e i).property).symm

/-- `κ^♯ = Π(kN)`, `v^♯ = Πv_Σ`, `U = κ-v` and `d = δ - g(v_Σ,N)`. -/
theorem lapse_fields :
    (jet h p).sharp (jet h p).kappa = (jet h p).proj ((jet h p).sharp ((jet h p).k (h.N p))) ∧
    (jet h p).sharp (jet h p).v = (jet h p).proj (lapseGradient h p) ∧
    (jet h p).sharp (jet h p).U =
      (jet h p).proj ((jet h p).sharp ((jet h p).k (h.N p))) - (jet h p).proj (lapseGradient h p) ∧
    (jet h p).d = (jet h p).delta - g p (lapseGradient h p) (h.N p) := by
  have hl := jet_laws h ho p
  have h₁ : (jet h p).sharp (jet h p).kappa =
      (jet h p).proj ((jet h p).sharp ((jet h p).k (h.N p))) := (hl.proj_sharp _).symm
  have h₂ : (jet h p).sharp (jet h p).v = (jet h p).proj (lapseGradient h p) := by
    refine hl.ext fun Z => ?_
    rw [hl.sharp_pair,hl.proj_symm,Jet.v_apply]
    refine (gradient_pair h _ ?_).symm
    exact (h.T_perp_iff p _).mp (hl.T_pair Z)
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [← h₁,← h₂]
    refine hl.ext fun Z => ?_
    rw [map_sub,sub_apply,hl.sharp_pair,hl.sharp_pair,hl.sharp_pair,Jet.U_apply]
  · rw [lapse_pair h p (h.N_tangent p)]
    rfl

/-- `α` in terms of the ambient derivatives of `L` and `T`. -/
theorem alpha_eq : alpha h p = h.der h.L p (h.N p) - h.der h.T p (h.N p) +
    (jet h p).delta • h.T p := by
  have hd : g p (h.der h.N p (h.N p)) (h.T p) = (jet h p).delta := by
    rw [derivative_normal,map_sub,sub_apply,normal_length,sub_zero]
    exact (jet_laws h ho p).DL_T _
  rw [alpha,nabla,hd,derivative_normal]

end Curvature.Optical.HessianProjection
