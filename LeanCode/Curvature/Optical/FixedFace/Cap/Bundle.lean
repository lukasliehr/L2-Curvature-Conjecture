import Curvature.Heat.Plane.Metric
import Curvature.Heat.Scale.Operators.Pair
import Curvature.Interpolation.Lower
import Curvature.Optical.Estimates.Ordinary

/-!
# Sobolev pairs of a metric bundle on a cap

Definition `st:fd109-1:cap-spaces`, the spaces. A metric bundle over the full plane is given in a
smooth orthonormal frame, so its connection has skew coefficients. The first order space is the
closure of the pairs (F,∇F) for compact smooth F. Integration by parts against compact tests shows
that its first projection is injective, and the half-order space is the quadratic real
interpolation space of L² with this graph. The norms are defined for the quadratic convention
`p = 2` and the sum convention `p = 1`, which are compared with the factors one and √2.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.FixedFace

open Heat.Plane (Comparable X)
open Interpolation (inclusion Pair)
open Sobolev (axis)

/-- A real metric bundle over the plane with a metric connection, in a smooth orthonormal frame.
The base has a metric P and a smooth orthonormal frame `e_1,e_2`, and `∇_{e_a}F = ∂_{e_a}F + ω_aF`
for the components F of a section, with skew coefficients `ω_a`. -/
structure CapBundle (K : ℝ) (ι : Type*) [Fintype ι] where
  plane : Comparable K
  axes : Fin 2 → X → X
  smooth_axes : ∀ a, ContDiff ℝ ∞ (axes a)
  ortho : ∀ x a b, plane.g x (axes a x) (axes b x) = if a = b then 1 else 0
  conn : Fin 2 → X → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι
  smooth_conn : ∀ a, ContDiff ℝ ∞ (conn a)
  skew : ∀ a x u v, ⟪conn a x u,v⟫ = -⟪u,conn a x v⟫

namespace CapBundle

variable {K : ℝ} {ι : Type*} [Fintype ι] (B : CapBundle K ι)

local notation "W" => EuclideanSpace ℝ ι
local notation "W₂" => PiLp 2 fun _ : Fin 2 => EuclideanSpace ℝ ι
local notation "μ" => B.plane.μ

/-- The components of the covariant derivative ∇F in the frame `e_1,e_2`. -/
def gradient (F : X → W) (x : X) : W₂ :=
  WithLp.toLp 2 fun a => fderiv ℝ F x (B.axes a x) + B.conn a x (F x)

theorem gradient_apply (F : X → W) (x : X) (a : Fin 2) :
    B.gradient F x a = fderiv ℝ F x (B.axes a x) + B.conn a x (F x) := rfl

theorem gradient_smooth {F : X → W} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (B.gradient F) := by
  refine (PiLp.contDiff_toLp (𝕜 := ℝ) (n := ∞) (p := 2)).comp (contDiff_pi.mpr fun a => ?_)
  exact ((hF.fderiv_right (by simp)).clm_apply (B.smooth_axes a)).add
    ((B.smooth_conn a).clm_apply hF)

theorem gradient_compact {F : X → W} (hF : HasCompactSupport F) :
    HasCompactSupport (B.gradient F) := by
  refine HasCompactSupport.intro hF fun x hx => ?_
  have h : F =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  ext a i
  simp [gradient_apply,h.fderiv_eq (𝕜 := ℝ),h.eq_of_nhds]

theorem gradient_add {F G : X → W} {x : X} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    B.gradient (F + G) x = B.gradient F x + B.gradient G x := by
  refine PiLp.ext fun a => ?_
  rw [PiLp.add_apply]
  simp only [gradient_apply,fderiv_add hF hG,add_apply,Pi.add_apply,map_add]
  abel

theorem gradient_smul {F : X → W} {x : X} (hF : DifferentiableAt ℝ F x) (c : ℝ) :
    B.gradient (c • F) x = c • B.gradient F x := by
  refine PiLp.ext fun a => ?_
  rw [PiLp.smul_apply]
  simp only [gradient_apply,fderiv_const_smul hF,smul_apply,Pi.smul_apply,map_smul,smul_add]

/-- The area classes of sections. -/
abbrev Sections := Lp (EuclideanSpace ℝ ι) 2 B.plane.μ

/-- The area classes of covariant derivatives. -/
abbrev Slopes := Lp (PiLp 2 fun _ : Fin 2 => EuclideanSpace ℝ ι) 2 B.plane.μ

/-- The pairs `(F,∇F)` for compact smooth sections F. -/
def core : Submodule ℝ (B.Sections × B.Slopes) where
  carrier := {w | ∃ F : X → W, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
    ⇑w.1 =ᵐ[μ] F ∧ ⇑w.2 =ᵐ[μ] B.gradient F}
  zero_mem' := ⟨0,contDiff_const,HasCompactSupport.zero,Lp.coeFn_zero _ _ _,by
    refine (Lp.coeFn_zero _ _ _).trans (.of_forall fun x => ?_)
    have h := B.gradient_smul (F := 0) (x := x) (differentiableAt_const _) 0
    rw [zero_smul,zero_smul] at h
    exact h.symm⟩
  add_mem' := by
    rintro w z ⟨F,hF,hF',h₁,h₂⟩ ⟨G,hG,hG',h₃,h₄⟩
    refine ⟨F + G,hF.add hG,hF'.add hG',(Lp.coeFn_add _ _).trans (h₁.add h₃),?_⟩
    refine ((Lp.coeFn_add _ _).trans (h₂.add h₄)).trans (.of_forall fun x => ?_)
    exact (B.gradient_add (hF.differentiable (by simp) x) (hG.differentiable (by simp) x)).symm
  smul_mem' := by
    rintro c w ⟨F,hF,hF',h₁,h₂⟩
    refine ⟨c • F,contDiff_const.smul hF,hF'.smul_left (f := fun _ => c),
      (Lp.coeFn_smul _ _).trans (h₁.const_smul c),?_⟩
    refine ((Lp.coeFn_smul _ _).trans (h₂.const_smul c)).trans (.of_forall fun x => ?_)
    exact (B.gradient_smul (hF.differentiable (by simp) x) c).symm

/-! ## The first projection is injective -/

section Parts

variable {φ : X → ℝ}

private def probe (φ : X → ℝ) (a j : Fin 2) (x : X) : ℝ := B.plane.ρ x * φ x * B.axes a x j

private def adjoint (φ : X → ℝ) (a : Fin 2) (x : X) : ℝ :=
  -(∑ j, fderiv ℝ (B.probe φ a j) x (axis j)) / B.plane.ρ x

private theorem probe_smooth (hd : ContDiff ℝ ∞ φ) (a j : Fin 2) :
    ContDiff ℝ ∞ (B.probe φ a j) :=
  (B.plane.density_smooth.mul hd).mul
    ((EuclideanSpace.proj j : X →L[ℝ] ℝ).contDiff.comp (B.smooth_axes a))

private theorem probe_compact (hc : HasCompactSupport φ) (a j : Fin 2) :
    HasCompactSupport (B.probe φ a j) :=
  HasCompactSupport.intro hc fun x hx => by
    rw [probe,image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_mul]

private theorem adjoint_smooth (hd : ContDiff ℝ ∞ φ) (a : Fin 2) :
    ContDiff ℝ ∞ (B.adjoint φ a) :=
  (ContDiff.sum fun j _ => ((B.probe_smooth hd a j).fderiv_right (by simp)).clm_apply
    (contDiff_const (c := axis j))).neg.div B.plane.density_smooth
      fun x => (B.plane.density_pos x).ne'

private theorem adjoint_compact (hc : HasCompactSupport φ) (a : Fin 2) :
    HasCompactSupport (B.adjoint φ a) := by
  refine HasCompactSupport.intro (K := tsupport φ) hc fun x hx => ?_
  have h (j : Fin 2) : B.probe φ a j =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [probe,show φ y = 0 from hy]
  simp only [adjoint,fun j => (h j).fderiv_eq (𝕜 := ℝ),fderiv_const_apply,zero_apply,
    Finset.sum_const_zero,neg_zero,zero_div]

private theorem area_integral (f : X → ℝ) : (∫ x, f x ∂μ) = ∫ x, B.plane.ρ x * f x := by
  rw [Comparable.μ,integral_withDensity_eq_integral_toReal_smul
    B.plane.density_smooth.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (B.plane.density_pos x).le,smul_eq_mul]

private theorem axis_parts (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (a : Fin 2)
    {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    (∫ x, φ x * fderiv ℝ f x (B.axes a x) ∂μ) = ∫ x, B.adjoint φ a x * f x ∂μ := by
  have ha (j : Fin 2) : Integrable (fun x => B.probe φ a j x * fderiv ℝ f x (axis j)) :=
    ((B.probe_smooth hd a j).continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (B.probe_compact hc a j).mul_right
  have hb (j : Fin 2) : Integrable (fun x => fderiv ℝ (B.probe φ a j) x (axis j) * f x) :=
    ((((B.probe_smooth hd a j).continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hf.continuous).integrable_of_hasCompactSupport hk.mul_left
  have hp (j : Fin 2) := Ordinary.by_parts (u := B.probe φ a j) (φ := f) (axis j)
    (fun x _ => (B.probe_smooth hd a j).differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x)
    (((B.probe_smooth hd a j).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      hk.mul_left) (hb j) (ha j)
  have he (x : X) : B.plane.ρ x * (φ x * fderiv ℝ f x (B.axes a x)) =
      ∑ j, B.probe φ a j x * fderiv ℝ f x (axis j) := by
    conv_lhs => rw [← Sobolev.sum_coord_axis (B.axes a x),map_sum]
    simp only [map_smul,smul_eq_mul,Finset.mul_sum,probe,mul_assoc]
  have hw (x : X) : B.plane.ρ x * (B.adjoint φ a x * f x) =
      -(∑ j, fderiv ℝ (B.probe φ a j) x (axis j) * f x) := by
    rw [adjoint,← mul_assoc,mul_div_cancel₀ _ (B.plane.density_pos x).ne',neg_mul,Finset.sum_mul]
  rw [B.area_integral,B.area_integral]
  simp_rw [he,hw]
  rw [integral_finsetSum _ (fun j _ => ha j),integral_neg,integral_finsetSum _ (fun j _ => hb j),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => hp j

/-- The adjoint of the covariant derivative on a compact test. -/
private def test (φ : X → ℝ) (v : W₂) (x : X) : W :=
  ∑ a, (B.adjoint φ a x • v a - φ x • B.conn a x (v a))

private theorem test_smooth (hd : ContDiff ℝ ∞ φ) (v : W₂) : ContDiff ℝ ∞ (B.test φ v) :=
  ContDiff.sum fun a _ => ((B.adjoint_smooth hd a).smul contDiff_const).sub
    (hd.smul ((B.smooth_conn a).clm_apply contDiff_const))

private theorem test_compact (hc : HasCompactSupport φ) (v : W₂) :
    HasCompactSupport (B.test φ v) := by
  refine HasCompactSupport.intro (K := (⋃ a, tsupport (B.adjoint φ a)) ∪ tsupport φ)
    ((isCompact_iUnion fun a => B.adjoint_compact hc a).union hc) fun x hx => ?_
  have h₁ (a : Fin 2) : B.adjoint φ a x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (Or.inl (mem_iUnion.mpr ⟨a,h⟩))
  have h₂ : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (Or.inr h)
  simp [test,h₁,h₂]

private theorem parts (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : W₂) {F : X → W}
    (hF : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    (∫ x, ⟪φ x • v,B.gradient F x⟫ ∂μ) = ∫ x, ⟪B.test φ v x,F x⟫ ∂μ := by
  let f (a : Fin 2) (x : X) : ℝ := ⟪v a,F x⟫
  have hf (a) : ContDiff ℝ ∞ (f a) := (innerSL ℝ (v a)).contDiff.comp hF
  have hs (a) : HasCompactSupport (f a) :=
    hk.comp_left (g := fun w => ⟪v a,w⟫) (inner_zero_right _)
  have hD (a : Fin 2) (x y : X) : fderiv ℝ (f a) x y = ⟪v a,fderiv ℝ F x y⟫ :=
    DFunLike.congr_fun (((innerSL ℝ (v a)).hasFDerivAt.comp x
      (hF.differentiable (by simp) x).hasFDerivAt).fderiv) y
  let c (a : Fin 2) (x : X) : ℝ := φ x * ⟪v a,B.conn a x (F x)⟫
  have hi (a) : Integrable (fun x => φ x * fderiv ℝ (f a) x (B.axes a x)) μ :=
    (hd.continuous.mul (((hf a).continuous_fderiv (by simp)).clm_apply
      (B.smooth_axes a).continuous)).integrable_of_hasCompactSupport hc.mul_right
  have hj (a) : Integrable (c a) μ :=
    (hd.continuous.mul (continuous_const.inner
      ((B.smooth_conn a).clm_apply hF).continuous)).integrable_of_hasCompactSupport hc.mul_right
  have hl (a) : Integrable (fun x => B.adjoint φ a x * f a x) μ :=
    ((B.adjoint_smooth hd a).continuous.mul (hf a).continuous).integrable_of_hasCompactSupport
      (B.adjoint_compact hc a).mul_right
  have h₁ (x : X) : ⟪φ x • v,B.gradient F x⟫ =
      ∑ a, (φ x * fderiv ℝ (f a) x (B.axes a x) + c a x) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [PiLp.smul_apply,real_inner_smul_left,gradient_apply,inner_add_right,hD,mul_add]
  have h₂ (x : X) : ⟪B.test φ v x,F x⟫ = ∑ a, (B.adjoint φ a x * f a x + c a x) := by
    rw [test,sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,B.skew]
    ring
  simp_rw [h₁,h₂]
  refine (integral_finsetSum _ fun a _ => (hi a).add (hj a)).trans
    (Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
      (integral_finsetSum _ fun a _ => (hl a).add (hj a)).symm)
  refine (integral_add (hi a) (hj a)).trans (Eq.trans ?_ (integral_add (hl a) (hj a)).symm)
  rw [B.axis_parts hd hc a (hf a) (hs a)]

private theorem test_memLp (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : W₂) :
    MemLp (B.test φ v) 2 μ :=
  (B.test_smooth hd v).continuous.memLp_of_hasCompactSupport (B.test_compact hc v)

private theorem closure_parts (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : W₂)
    {w : B.Sections × B.Slopes} (hw : w ∈ closure (B.core : Set (B.Sections × B.Slopes))) :
    (∫ x, ⟪φ x • v,w.2 x⟫ ∂μ) = ⟪(B.test_memLp hd hc v).toLp _,w.1⟫ := by
  have hv : MemLp (fun x => φ x • v) 2 μ :=
    (hd.continuous.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
  have hu := B.test_memLp hd hc v
  have he : closure (B.core : Set (B.Sections × B.Slopes)) ⊆
      {w | ⟪hv.toLp _,w.2⟫ = ⟪hu.toLp _,w.1⟫} := by
    refine closure_minimal ?_ (isClosed_eq (continuous_const.inner continuous_snd)
      (continuous_const.inner continuous_fst))
    rintro w ⟨F,hF,hk,h₁,h₂⟩
    change ⟪hv.toLp _,w.2⟫ = ⟪hu.toLp _,w.1⟫
    rw [L2.inner_def,L2.inner_def]
    refine Eq.trans ?_ ((B.parts hd hc v hF hk).trans ?_)
    · refine integral_congr_ae ?_
      filter_upwards [hv.coeFn_toLp,h₂] with x hx hy
      rw [hx,hy]
    · refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp,h₁] with x hx hy
      rw [hx,hy]
  have hz : ⟪hv.toLp _,w.2⟫ = ⟪hu.toLp _,w.1⟫ := he hw
  rw [← hz,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

end Parts

private theorem vanish {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m : Measure X} [IsLocallyFiniteMeasure m] {w : Lp V 2 m}
    (h : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : V,
      (∫ x, ⟪φ x • v,w x⟫ ∂m) = 0) : w = 0 := by
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  apply ae_eq_of_integral_contDiff_smul_eq (f' := fun _ => (0 : V))
    ((Lp.memLp w).locallyIntegrable (by norm_num)) (locallyIntegrable_const _)
  intro φ hd hc
  have hφ : MemLp φ 2 m := hd.continuous.memLp_of_hasCompactSupport hc
  have hi : Integrable (fun x => φ x • w x) m :=
    memLp_one_iff_integrable.mp ((Lp.memLp w).smul hφ)
  apply ext_inner_left ℝ
  intro v
  simp only [smul_zero,integral_zero,inner_zero_right]
  rw [← integral_inner hi]
  simpa only [real_inner_smul_left,real_inner_smul_right] using h φ hd hc v

/-- In the closure of the pairs `(F,∇F)` the section determines the derivative. -/
theorem closure_injective {w : B.Sections × B.Slopes}
    (hw : w ∈ closure (B.core : Set (B.Sections × B.Slopes))) (h : w.1 = 0) : w.2 = 0 :=
  vanish fun φ hd hc v => by rw [B.closure_parts hd hc v hw,h,inner_zero_right]

/-! ## The first order graph and the half-order norm -/

section Graph

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The first order space, as the closed graph of ∇ with the norm of exponent p on the pairs. The
geometric norm has `p = 2`, and `p = 1` is the sum convention. -/
def graph : Submodule ℝ (WithLp p (B.Sections × B.Slopes)) :=
  (B.core.comap (WithLp.linearEquiv p ℝ (B.Sections × B.Slopes)).toLinearMap).topologicalClosure

theorem mem_graph {w : WithLp p (B.Sections × B.Slopes)} :
    w ∈ B.graph p ↔ w.ofLp ∈ closure (B.core : Set (B.Sections × B.Slopes)) := by
  change w ∈ closure _ ↔ w ∈ (WithLp.homeomorphProd p B.Sections B.Slopes) ⁻¹' closure _
  rw [Homeomorph.preimage_closure]
  rfl

/-- The first projection of the graph. -/
def first : B.graph p →ₗ[ℝ] B.Sections := (WithLp.fstₗ p ℝ _ _).comp (B.graph p).subtype

theorem first_injective : Function.Injective (B.first p) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw => Subtype.ext ?_
  apply (WithLp.equiv p _).injective
  exact Prod.ext hw (B.closure_injective ((B.mem_graph p).mp w.property) hw)

/-- The pair of L² and the first order space inside L². -/
def pair : Pair ℝ B.Sections B.Sections (B.graph p) := inclusion (B.first p) (B.first_injective p)

open Classical in
/-- The norm of `(L²,H¹)_{1/2,2}`, infinite off L², of a section with components f. -/
def half (f : X → W) : ℝ≥0∞ :=
  if h : MemLp f 2 B.plane.μ then (B.pair p).size (1/2) (h.toLp f) else ⊤

variable {p}

theorem half_of_memLp {f : X → W} (h : MemLp f 2 B.plane.μ) :
    B.half p f = (B.pair p).size (1/2) (h.toLp f) := dif_pos h

theorem half_top {f : X → W} (h : ¬MemLp f 2 B.plane.μ) : B.half p f = ⊤ := dif_neg h

theorem half_congr {f g : X → W} (h : f =ᵐ[B.plane.μ] g) : B.half p f = B.half p g := by
  by_cases hf : MemLp f 2 B.plane.μ
  · rw [B.half_of_memLp hf,B.half_of_memLp ((memLp_congr_ae h).mp hf),
      MemLp.toLp_congr hf ((memLp_congr_ae h).mp hf) h]
  · rw [B.half_top hf,B.half_top (mt (memLp_congr_ae h).mpr hf)]

theorem half_add {f g : X → W} (hf : MemLp f 2 B.plane.μ) (hg : MemLp g 2 B.plane.μ) :
    B.half p (f + g) ≤ B.half p f + B.half p g := by
  rw [B.half_of_memLp hf,B.half_of_memLp hg,B.half_of_memLp (hf.add hg),MemLp.toLp_add]
  exact (B.pair p).size_add _ (Pair.mem_inclusion _ _) (Pair.mem_inclusion _ _)

/-- Two conventions for the norm on the pairs give comparable half-order norms. -/
theorem half_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {b : ℝ} (hb : 1 ≤ b)
    (h : ∀ w : B.Sections × B.Slopes, ‖WithLp.toLp q w‖ ≤ b * ‖WithLp.toLp p w‖) (f : X → W) :
    B.half q f ≤ ENNReal.ofReal b * B.half p f := by
  by_cases hf : MemLp f 2 B.plane.μ
  swap
  · rw [B.half_top (p := p) hf,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']
    exact le_top
  let A : (B.pair p).total →ₗ[ℝ] (B.pair q).total :=
    { toFun := fun u => ⟨u.val,Pair.mem_inclusion _ _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have H := (Pair.interpolation_map (B.pair p) (B.pair q) A zero_le_one (zero_le_one.trans hb)
    (fun u => ⟨u,rfl,(one_mul _).ge⟩)
    (fun w => ⟨⟨WithLp.toLp q w.val.ofLp,(B.mem_graph q).mpr ((B.mem_graph p).mp w.property)⟩,rfl,
      h _⟩) (1/2) ⟨hf.toLp f,Pair.mem_inclusion _ _⟩).2
  rw [max_eq_right hb] at H
  rw [B.half_of_memLp hf,B.half_of_memLp hf]
  exact H

end Graph

/-- The quadratic norm and the sum norm on the pairs. -/
theorem graph_norms (w : B.Sections × B.Slopes) :
    ‖WithLp.toLp 2 w‖ = √(‖w.1‖^2 + ‖w.2‖^2) ∧ ‖WithLp.toLp 1 w‖ = ‖w.1‖ + ‖w.2‖ ∧
      √(‖w.1‖^2 + ‖w.2‖^2) ≤ ‖w.1‖ + ‖w.2‖ ∧
        ‖w.1‖ + ‖w.2‖ ≤ √2 * √(‖w.1‖^2 + ‖w.2‖^2) := by
  have h₁ := norm_nonneg w.1
  have h₂ := norm_nonneg w.2
  refine ⟨WithLp.prod_norm_eq_of_L2 _,WithLp.prod_norm_eq_of_L1 _,?_,?_⟩
  · refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [mul_nonneg h₁ h₂]
  · rw [← Real.sqrt_mul zero_le_two]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith only [sq_nonneg (‖w.1‖-‖w.2‖)]

/-- The half-order norms for the quadratic convention and for the sum convention. -/
theorem half_compare (f : X → W) :
    B.half 2 f ≤ B.half 1 f ∧ B.half 1 f ≤ ENNReal.ofReal √2 * B.half 2 f := by
  constructor
  · have h := B.half_le (p := 1) (q := 2) le_rfl (fun w => by
      obtain ⟨h₁,h₂,h₃,-⟩ := B.graph_norms w
      rw [h₁,h₂,one_mul]
      exact h₃) f
    rwa [ENNReal.ofReal_one,one_mul] at h
  · refine B.half_le (Real.one_le_sqrt.mpr one_le_two) (fun w => ?_) f
    obtain ⟨h₁,h₂,-,h₃⟩ := B.graph_norms w
    rw [h₁,h₂]
    exact h₃

end CapBundle
end Curvature.Optical.FixedFace
