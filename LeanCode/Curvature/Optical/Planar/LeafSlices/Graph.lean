import Curvature.Optical.Planar.LeafSlices.Frame
import Curvature.Sharp.Frame.Core

/-!
# Limits of smooth compact tensors in the leaf graph

For `st:fm095-1:leaf-slices` the space `𝖧¹` of a leaf is the closure of the
smooth compact tensors together with their covariant gradients. If such
tensors and their gradients converge in L², the limits are an element of the
graph and its graph derivative. The frame of the leaf is arbitrary.
-/

open Filter MeasureTheory Set Module Bundle Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Bundle Manifold
noncomputable section

namespace Curvature.Optical.Planar.LeafSlices

open Sharp (X)
open Sharp.Frame
open Sobolev (axis Gradient Complexified)
open Sobolev.Complexified (embed)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000

variable {K : ℝ} {M : ℝ≥0∞} (L : Leaf K M) {r p q : ℕ}

/-- The class of `F` belongs to the graph space of the leaf and its graph
derivative is the class of `W`, whose first covariant slot is the new one. -/
def InGraph (F : X → Tensor X p q) (W : X → Tensor X p (q+1)) : Prop :=
  ∃ v : L.Space (p+q), ⇑(L.include₁ (p+q) v) =ᵐ[L.P.μ] L.list F ∧
    ∀ᵐ x ∂L.P.μ, (L.bundle (p+q)).covectorRep L.P (L.gradient₁ (p+q) v).val x =
      fun i => embed (L.list (slot W i) x)

theorem rows_sub {f g : X → ListSpace r} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    L.rows (f - g) = L.rows f - L.rows g := by
  funext x
  apply PiLp.ext
  intro i
  change L.derivative (f - g) x (axis i) = L.derivative f x (axis i) - L.derivative g x (axis i)
  rw [Leaf.derivative,Leaf.derivative,Leaf.derivative,
    fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),Pi.sub_apply,
    map_sub]
  simp only [_root_.sub_apply]
  abel

theorem rows_continuous {f : X → ListSpace r} (hf : ContDiff ℝ ∞ f) : Continuous (L.rows f) := by
  have hd := (L.derivative_smooth isOpen_univ hf.contDiffOn).continuousOn
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (continuousOn_univ.mp hd).clm_apply continuous_const)

theorem lift_rows (f : Leaf.Test r) :
    ∀ᵐ x ∂L.P.μ, (L.bundle r).covectorRep L.P (L.gradient₁ r (L.lift f)).val x =
      fun i => embed (L.rows f x i) := by
  let B := L.bundle r
  let z := B.testDeriv (L.test f)
  filter_upwards [B.formTestClassLp_ae L.P 2 z] with x hx
  have he : (((B.formCoords L.P).iso x).symm (B.formTestClass L.P z x)) = z.val x :=
    (congrArg ((B.formCoords L.P).iso x).symm hx).trans (LinearEquiv.symm_apply_apply _ _)
  exact he.trans (funext fun i => L.derivative_test f x i)

private theorem triangle {E : Type*} [NormedAddCommGroup E] {μ : Measure X} {a b c : X → E}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hc : MemLp c 2 μ) :
    (eLpNorm (a - b) 2 μ).toReal ≤ (eLpNorm (a - c) 2 μ).toReal + (eLpNorm (b - c) 2 μ).toReal := by
  rw [← ENNReal.toReal_add (ha.sub hc).2.ne (hb.sub hc).2.ne]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(ha.sub hc).2.ne,(hb.sub hc).2.ne⟩) ?_
  have he : a - b = (a - c) - (b - c) := by abel
  rw [he]
  exact eLpNorm_sub_le (ha.sub hc).1 (hb.sub hc).1 (by norm_num)

private theorem test_mem (f : Leaf.Test r) : MemLp (⇑f) 2 L.P.μ :=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

theorem rows_mem (f : Leaf.Test r) : MemLp (L.rows f) 2 L.P.μ := by
  refine (rows_continuous L f.contDiff).memLp_of_hasCompactSupport ?_
  refine HasCompactSupport.intro f.hasCompactSupport fun x hx => ?_
  apply PiLp.ext
  intro i
  change L.derivative f x (axis i) = 0
  have h₁ : f x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h₂ : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (tsupport_fderiv_subset ℝ h))
  rw [Leaf.derivative,h₁,h₂,map_zero,sub_zero,zero_apply]

private theorem lift_dist (f g : Leaf.Test r) {u : X → ListSpace r}
    {w : X → Gradient 2 (ListSpace r)} (hu : MemLp u 2 L.P.μ) (hw : MemLp w 2 L.P.μ) :
    dist (L.lift f) (L.lift g) ≤
      ((eLpNorm (⇑f - u) 2 L.P.μ).toReal + √K * (eLpNorm (L.rows f - w) 2 L.P.μ).toReal) +
      ((eLpNorm (⇑g - u) 2 L.P.μ).toReal + √K * (eLpNorm (L.rows g - w) 2 L.P.μ).toReal) := by
  rw [dist_eq_norm,← L.lift_sub]
  refine (L.lift_norm (f - g)).trans_le ?_
  have h₁ := triangle (test_mem L f) (test_mem L g) hu
  have h₂ := triangle (rows_mem L f) (rows_mem L g) hw
  have h₃ : (eLpNorm (L.gradLength (⇑f - ⇑g)) 2 L.P.μ).toReal ≤
      √K * (eLpNorm (L.rows f - L.rows g) 2 L.P.μ).toReal := by
    have hm : MemLp (L.rows f - L.rows g) 2 L.P.μ := (rows_mem L f).sub (rows_mem L g)
    have hb : eLpNorm (L.gradLength (⇑f - ⇑g)) 2 L.P.μ ≤
        ENNReal.ofReal (√K) * eLpNorm (L.rows f - L.rows g) 2 L.P.μ := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
      rw [← rows_sub L f.contDiff g.contDiff,Real.norm_of_nonneg
        (show 0 ≤ L.gradLength (⇑f - ⇑g) x from norm_nonneg _)]
      exact (L.gradLength_bounds _ x).2
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.2.ne) hb
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg K)] at ht
  have h₄ := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg K)
  have h₅ : L.testNorm (⇑(f - g)) ≤ (eLpNorm (⇑f - ⇑g) 2 L.P.μ).toReal +
      (eLpNorm (L.gradLength (⇑f - ⇑g)) 2 L.P.μ).toReal := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    change (eLpNorm (⇑f - ⇑g) 2 L.P.μ).toReal ^ 2 +
      (eLpNorm (L.gradLength (⇑f - ⇑g)) 2 L.P.μ).toReal ^ 2 ≤ _
    nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := eLpNorm (⇑f - ⇑g) 2 L.P.μ))
      (ENNReal.toReal_nonneg (a := eLpNorm (L.gradLength (⇑f - ⇑g)) 2 L.P.μ))]
  linarith

section Limits

variable {A E Z : Type*} [NormedAddCommGroup A] [NormedAddCommGroup E] [TopologicalSpace Z]
    [T2Space Z] {μ : Measure X} {a : ℕ → Lp A 2 μ} {b : Lp A 2 μ}

private theorem value_limit {f : ℕ → X → A} {u : X → A} (h : Tendsto a atTop (𝓝 b))
    (he : ∀ n, ⇑(a n) =ᵐ[μ] f n) (hm : ∀ n, AEStronglyMeasurable (f n) μ)
    (hu : AEStronglyMeasurable u μ)
    (hf : Tendsto (fun n => eLpNorm (f n - u) 2 μ) atTop (𝓝 0)) : ⇑b =ᵐ[μ] u := by
  have h₁ := tendstoInMeasure_of_tendsto_Lp h
  have h₂ := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hm hu hf
  exact tendstoInMeasure_ae_unique (h₁.congr' (.of_forall he) EventuallyEq.rfl) h₂

private theorem rows_limit {f : ℕ → X → E} {w : X → E} (h : Tendsto a atTop (𝓝 b))
    (hm : ∀ n, AEStronglyMeasurable (f n) μ) (hw : AEStronglyMeasurable w μ)
    (hf : Tendsto (fun n => eLpNorm (f n - w) 2 μ) atTop (𝓝 0))
    (D : X → A → Z) (C : E → Z) (hD : ∀ x, Continuous (D x)) (hC : Continuous C)
    (he : ∀ n, ∀ᵐ x ∂μ, D x (a n x) = C (f n x)) : ∀ᵐ x ∂μ, D x (b x) = C (w x) := by
  obtain ⟨s,hs,hs'⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hm hw
    hf).exists_seq_tendsto_ae
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (h.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hs',hk',ae_all_iff.mpr he] with x hx hx' hr
  have h₂ := ((hD x).tendsto _).comp hx'
  have h₃ := ((hC.tendsto _).comp hx).comp hk.tendsto_atTop
  exact tendsto_nhds_unique h₂ (h₃.congr fun n => (hr (s (k n))).symm)

end Limits

private theorem lift_cauchy {u : X → ListSpace r} {w : X → Gradient 2 (ListSpace r)}
    (hu : MemLp u 2 L.P.μ) (hw : MemLp w 2 L.P.μ) (f : ℕ → Leaf.Test r)
    (hf : Tendsto (fun n => eLpNorm (⇑(f n) - u) 2 L.P.μ) atTop (𝓝 0))
    (hd : Tendsto (fun n => eLpNorm (L.rows (f n) - w) 2 L.P.μ) atTop (𝓝 0)) :
    CauchySeq fun n => L.lift (f n) := by
  let b (n : ℕ) := (eLpNorm (⇑(f n) - u) 2 L.P.μ).toReal +
    √K * (eLpNorm (L.rows (f n) - w) 2 L.P.μ).toReal
  have hb : Tendsto b atTop (𝓝 0) := by
    have h₁ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf
    have h₂ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd).const_mul (√K)
    have h := h₁.add h₂
    simp only [ENNReal.toReal_zero,mul_zero,add_zero] at h
    exact h
  refine cauchySeq_iff_tendsto_dist_atTop_0.mpr ?_
  have hs : Tendsto (fun n : ℕ × ℕ => b n.1 + b n.2) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    have h := (hb.comp tendsto_fst).add (hb.comp (tendsto_snd (f := atTop) (g := atTop)))
    simp only [add_zero] at h
    exact h
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => lift_dist L (f n.1) (f n.2) hu hw) hs

private abbrev Raw (r : ℕ) := Heat.Plane.Rows (L.bundle r).ModelC

private def decode (r : ℕ) (x : X) (z : Raw L r) : Fin 2 → Complexified (ListSpace r) :=
  (((L.bundle r).formCoords L.P).iso x).symm z

private theorem decode_continuous (r : ℕ) (x : X) : Continuous (decode L r x) :=
  (((L.bundle r).formCoords L.P).iso x).symm.toContinuousLinearEquiv.continuous

private theorem decode_lift (f : Leaf.Test r) :
    ∀ᵐ x ∂L.P.μ, decode L r x ((L.gradient₁ r (L.lift f)).val x) =
      fun i => embed (L.rows f x i) := lift_rows L f

private theorem gradient_limit {w : X → Gradient 2 (ListSpace r)} (hw : MemLp w 2 L.P.μ)
    (f : ℕ → Leaf.Test r) {v : L.Space r}
    (hv : Tendsto (fun n => L.lift (f n)) atTop (𝓝 v))
    (hd : Tendsto (fun n => eLpNorm (L.rows (f n) - w) 2 L.P.μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂L.P.μ, decode L r x ((L.gradient₁ r v).val x) = fun i => embed (w x i) := by
  have h₂ : Tendsto (fun n => (L.gradient₁ r (L.lift (f n))).val) atTop
      (𝓝 (L.gradient₁ r v).val) :=
    (continuous_subtype_val.tendsto _).comp (((L.gradient₁ r).continuous.tendsto v).comp hv)
  exact rows_limit (A := Raw L r) (Z := Fin 2 → Complexified (ListSpace r)) h₂
    (fun n => (rows_mem L (f n)).1) hw.1 hd (decode L r)
    (fun g => fun i : Fin 2 => (embed (g i) : Complexified (ListSpace r)))
    (decode_continuous L r)
    (continuous_pi fun i => embed.continuous.comp (PiLp.continuous_apply 2 _ i))
    (fun n => decode_lift L (f n))

private theorem include_limit {u : X → ListSpace r} (hu : MemLp u 2 L.P.μ)
    (f : ℕ → Leaf.Test r) {v : L.Space r}
    (hv : Tendsto (fun n => L.lift (f n)) atTop (𝓝 v))
    (hf : Tendsto (fun n => eLpNorm (⇑(f n) - u) 2 L.P.μ) atTop (𝓝 0)) :
    ⇑(L.include₁ r v) =ᵐ[L.P.μ] u := by
  have h₁ : Tendsto (fun n => L.include₁ r (L.lift (f n))) atTop (𝓝 (L.include₁ r v)) :=
    ((L.include₁ r).continuous.tendsto v).comp hv
  exact value_limit h₁ (fun n => L.lift_ae (f n)) (fun n => (test_mem L (f n)).1) hu.1 hf

/-- L² limits of smooth compact lists and of their rows lie in the closed graph. -/
theorem graph_limit {u : X → ListSpace r} {w : X → Gradient 2 (ListSpace r)}
    (hu : MemLp u 2 L.P.μ) (hw : MemLp w 2 L.P.μ) (f : ℕ → Leaf.Test r)
    (hf : Tendsto (fun n => eLpNorm (⇑(f n) - u) 2 L.P.μ) atTop (𝓝 0))
    (hd : Tendsto (fun n => eLpNorm (L.rows (f n) - w) 2 L.P.μ) atTop (𝓝 0)) :
    ∃ v : L.Space r, ⇑(L.include₁ r v) =ᵐ[L.P.μ] u ∧
      ∀ᵐ x ∂L.P.μ, (L.bundle r).covectorRep L.P (L.gradient₁ r v).val x =
        fun i => embed (w x i) := by
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (lift_cauchy L hu hw f hf hd)
  exact ⟨v,include_limit L hu f hv hf,gradient_limit L hw f hv hd⟩

end Curvature.Optical.Planar.LeafSlices
