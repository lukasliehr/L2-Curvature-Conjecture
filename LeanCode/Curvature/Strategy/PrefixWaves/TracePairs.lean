import Curvature.ProductSlab.Completed.CapTrace.Trace
import Curvature.ProductSlab.Completed.SecondCompare
import Curvature.Strichartz.FixedFace.Annular

/-!
# The cap pair of an annular wave

For `depth:annular-wave`. A pair with `v,w ∈ L⁶(dx)` and `D_xv, w, D_xw, D_x²v ∈ L²(dx)` in the
sense of weak derivatives is the same as an element of `E₀ ∩ E_*`. If the wave `Φ = S_σf` of
fixed-face data has such traces at time 0 and `F = □Φ` lies in `L²(dV)`, the first completed
evolution with this pair and this source is `Φ`, with the first energy bound at `C = 10⁶K²`. The
comparison of `d_e²v` with `∇²v` at the cap is the one of the elements of `E_*`, which holds at
every single time.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.PrefixWaves

open Angular (Space)
open Angular.Frequency (Sign)
open Optical.NormalizedPhase.Interval
open ProductSlab (CommonChart Data Framed SumForcing Window chartWeight)
open Restart.Completed (Energy Graph Inter arr arr₂ valueL valueL_apply)
open Restart.Completed.Annular (LocallyExtends)
open Strichartz (boxD hessianD partialD secondD wave)
open Strichartz.CapTrace (TraceClasses)
open Strichartz.FixedFace (FirstSolution WaveData energyOne hessNorm_class homOne_iff initial
  jointPhase norm_length secondNorm_class strip_parts strip_rep)
open _root_.Curvature.Sobolev (Gradient HasWeakDeriv HasWeakGradient axis
  hasWeakDeriv_of_contDiffOn)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Pairs

/-- The norms of the cap traces in `depth:annular-wave`: `v,w ∈ L⁶(dx)` and
`D_xv, w, D_xw, D_x²v ∈ L²(dx)` with weak derivatives. -/
structure TraceNorms (v w : Space → ℂ) : Prop where
  position : MemLp v 6 volume
  velocity : MemLp w 6 volume
  gradient : ∃ p : Space → Gradient 3 ℂ, HasWeakGradient ⊤ v p ∧ MemLp p 2 volume
  velocity_two : MemLp w 2 volume
  velocity_gradient : ∃ p : Space → Gradient 3 ℂ, HasWeakGradient ⊤ w p ∧ MemLp p 2 volume
  second : ∃ H : Space → Gradient 3 (Gradient 3 ℂ),
    (∀ i j, HasWeakDeriv volume ⊤ [axis i,axis j] v fun x => H x i j) ∧ MemLp H 2 volume

variable {v w : Space → ℂ}

/-- A pair with these norms belongs to `E₀ ∩ E_*`. -/
theorem TraceNorms.pair (h : TraceNorms v w) (η : Ioc (0:ℝ) 1) : ∃ z : Inter η,
    (z.1.fst.fst.value : Space → ℂ) =ᵐ[volume] v ∧ (z.1.fst.snd : Space → ℂ) =ᵐ[volume] w := by
  obtain ⟨p,hp,hp₂⟩ := h.gradient
  obtain ⟨r,hr,hr₂⟩ := h.velocity_gradient
  obtain ⟨H,hH,hH₂⟩ := h.second
  obtain ⟨V,hV,-⟩ := _root_.Curvature.Sobolev.Homogeneous.exists_representative ℂ hp h.position hp₂
  obtain ⟨W,hW,-⟩ := _root_.Curvature.Sobolev.Homogeneous.exists_representative ℂ hr h.velocity hr₂
  obtain ⟨u,hu,hu'⟩ := (Graph.exists_iff (η := η) V W).mpr ⟨hH₂.toLp H,fun i j =>
    (hH i j).congr (ae_restrict_of_ae hV.symm) (ae_restrict_of_ae (hH₂.coeFn_toLp.mono
      fun x hx => congrArg (fun u : Gradient 3 (Gradient 3 ℂ) => u i j) hx.symm))⟩
  have hw := h.velocity_two.coeFn_toLp
  refine ⟨⟨WithLp.toLp 1 (WithLp.toLp 1 (V,h.velocity_two.toLp w),u),hu.symm,?_⟩,hV,hw⟩
  change (h.velocity_two.toLp w : Space → ℂ) =ᵐ[volume]
    (valueL (Graph.velocity u) : _root_.Curvature.Sobolev.Homogeneous.L6 ℂ)
  rw [valueL_apply,hu']
  exact hw.trans hW.symm

/-- The elements of `E₀ ∩ E_*` have these norms. -/
theorem TraceNorms.of_pair {η : Ioc (0:ℝ) 1} (z : Inter η)
    (hv : (z.1.fst.fst.value : Space → ℂ) =ᵐ[volume] v)
    (hw : (z.1.fst.snd : Space → ℂ) =ᵐ[volume] w) : TraceNorms v w := by
  have hw' : ((Graph.velocity z.1.snd).value : Space → ℂ) =ᵐ[volume] w := by
    have h := z.2.2
    rw [valueL_apply] at h
    exact h.symm.trans hw
  have hu := z.2.1
  refine ⟨(Lp.memLp _).ae_eq hv,(Lp.memLp _).ae_eq hw',⟨_,⟨?_,fun j => ?_⟩,
    Lp.memLp z.1.fst.fst.gradient⟩,(Lp.memLp _).ae_eq hw,⟨_,⟨?_,fun j => ?_⟩,
      Lp.memLp (Graph.velocity z.1.snd).gradient⟩,
    ⟨_,fun i j => ?_,Lp.memLp (Graph.hessian z.1.snd)⟩⟩
  · exact z.1.fst.fst.weak.1.congr (ae_restrict_of_ae hv)
  · exact (z.1.fst.fst.weak.2 j).congr (ae_restrict_of_ae hv) EventuallyEq.rfl
  · exact (Graph.velocity z.1.snd).weak.1.congr (ae_restrict_of_ae hw')
  · exact ((Graph.velocity z.1.snd).weak.2 j).congr (ae_restrict_of_ae hw') EventuallyEq.rfl
  · refine (Restart.Completed.isHessian_iff.mp (Graph.isHessian z.1.snd) i j).congr
      (ae_restrict_of_ae ?_) EventuallyEq.rfl
    rw [← hu]
    exact hv

/-- The classical derivatives of smooth traces are their weak derivatives. -/
theorem TraceNorms.of_classes (h : TraceClasses v w) : TraceNorms v w := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ v) := h.smooth_position.fderiv_right (m := ∞) (by simp)
  have weak {u : Space → ℂ} (hu : ContDiff ℝ ∞ u) :
      HasWeakGradient (⊤ : Opens Space) u fun x => arr (fderiv ℝ u x) :=
    ⟨hu.continuous.locallyIntegrable.locallyIntegrableOn _,fun j =>
      hasWeakDeriv_of_contDiffOn (hu.of_le (by simp)).contDiffOn (axis j)⟩
  refine ⟨h.position,h.velocity_six,⟨_,weak h.smooth_position,h.gradient⟩,h.velocity,
    ⟨_,weak h.smooth_velocity,h.velocity_gradient⟩,⟨_,fun i j => ?_,h.second⟩⟩
  have hj : ContDiff ℝ ∞ fun x => fderiv ℝ v x (axis j) := hd.clm_apply contDiff_const
  have key := ((weak h.smooth_position).2 j).append
    (hasWeakDeriv_of_contDiffOn (Ω := ⊤) (μ := volume) (hj.of_le (by simp)).contDiffOn (axis i))
  refine (key.perm (List.Perm.swap _ _ _)).congr EventuallyEq.rfl (.of_forall fun x => ?_)
  exact congrArg (fun L : Space →L[ℝ] ℂ => L (axis i))
    ((ContinuousLinearMap.apply ℝ ℂ (axis j)).hasFDerivAt.comp x
      (hd.differentiable (by simp) x).hasFDerivAt).fderiv

end Pairs

section Waves

variable {S : ℝ} {D : Data S} {Λ K ε M η : ℝ}

/-- The comparison `½‖∇²v‖ ≤ ‖d_e²v‖ ≤ 2‖∇²v‖` in `L²(dμ_s)` at one time, for the slice v of a
smooth function which is the position of an element of `E_*`. -/
theorem hessian_compare {W : Window S} (hc : CommonChart D W Λ K ε M η) {U : W.J × Space → ℂ}
    (hU : LocallyExtends A ∞ U) (s : W.J) {θ : Ioc (0:ℝ) 1} (u : Graph θ)
    (hu : ((Graph.position u).value : Space → ℂ) =ᵐ[volume] fun x => U (s,x)) :
    2⁻¹ * D.norm W 2 (hessianD (D.setting W) U) s ≤ D.norm W 2 (secondD (D.setting W) U) s ∧
      D.norm W 2 (secondD (D.setting W) U) s ≤
        2 * D.norm W 2 (hessianD (D.setting W) U) s := by
  obtain ⟨f,hf,rfl⟩ := strip_rep hU
  have h₁ : D.norm W 2 (hessianD (D.setting W) (f ∘ incl)) s = D.hessSize s u :=
    (norm_length ((strip_parts hf).hessian_norm (D.setting W)) s).trans (hessNorm_class hf s hu)
  have h₂ : D.norm W 2 (secondD (D.setting W) (f ∘ incl)) s = D.secondSize s u :=
    (norm_length ((strip_parts hf).second_norm (D.setting W)) s).trans (secondNorm_class hf s hu)
  rw [h₁,h₂]
  exact hc.second_compare s u

/-- The conclusions of `depth:annular-wave` for one annular wave Φ on the full product `[0,S] × ℝ³`,
with `(v,w) = (Φ,TΦ)|₀`, `F = □Φ` and `C = 10⁶K²`. -/
structure AnnularEvolution (hc : CommonChart D D.full Λ K ε M η) (Φ : D.full.J × Space → ℂ) :
    Prop where
  /-- The source lies in `L²(dV)`. -/
  source : MemLp (boxD (D.setting D.full) Φ) 2 (D.vol D.full)
  /-- The pair `(v,w)` belongs to `E₀ ∩ E_*`, and the first completed evolution with this pair at
  time 0 and with the source F equals `(Φ,TΦ)`. -/
  evolution : ∃ (z : Inter (chartWeight η)) (P : SumForcing D.full.a D.full.b)
    (y : C(Icc D.full.a D.full.b,Energy)),
    ((z.1.fst.fst.value : Space → ℂ) =ᵐ[volume] fun x => Φ (initial D.toFramed,x)) ∧
    ((z.1.fst.snd : Space → ℂ) =ᵐ[volume]
      fun x => partialD (D.setting D.full) Φ 0 (initial D.toFramed,x)) ∧
    y (initial D.toFramed) = z.1.fst ∧ FirstSolution hc Φ P y
  /-- `½‖∇²v‖ ≤ ‖d_e²v‖` in `L²(dμ₀)`. -/
  hessian_lower : 2⁻¹ * D.norm D.full 2 (hessianD (D.setting D.full) Φ) (initial D.toFramed) ≤
    D.norm D.full 2 (secondD (D.setting D.full) Φ) (initial D.toFramed)
  /-- `‖d_e²v‖ ≤ 2‖∇²v‖` in `L²(dμ₀)`. -/
  hessian_upper : D.norm D.full 2 (secondD (D.setting D.full) Φ) (initial D.toFramed) ≤
    2 * D.norm D.full 2 (hessianD (D.setting D.full) Φ) (initial D.toFramed)
  /-- The first energy is at most `C(D₁(0;v,w) + √(2S)‖F‖_{L²(dV)})`. -/
  energy : (⨆ t, energyOne D.toFramed D.full Φ t) + D.firstFaces D.full Φ ≤
    ENNReal.ofReal (10 ^ 6 * K ^ 2) * (energyOne D.toFramed D.full Φ (initial D.toFramed) +
      ENNReal.ofReal √(2 * S) * D.total D.full 2 (boxD (D.setting D.full) Φ))

/-- The first annular evolution for fixed-face data, a square integrable source and a cap pair in
`E₀ ∩ E_*`. -/
theorem annular_evolution (h : WaveData D Λ K ε M η) (σ : Sign) {f : Space → ℂ}
    (hf : Strichartz.Annular f)
    (hF : MemLp (boxD (D.setting D.full) (wave (jointPhase D σ) f)) 2 (D.vol D.full))
    (hT : TraceNorms (fun x => wave (jointPhase D σ) f (initial D.toFramed,x))
      fun x => partialD (D.setting D.full) (wave (jointPhase D σ) f) 0 (initial D.toFramed,x)) :
    AnnularEvolution h.chart (wave (jointPhase D σ) f) := by
  obtain ⟨z,hz,hz'⟩ := hT.pair (chartWeight η)
  have hΦ : LocallyExtends A ∞ (wave (jointPhase D σ) f) := h.wave_extends σ hf
  have hs : ContDiff ℝ ∞ fun x => wave (jointPhase D σ) f (initial D.toFramed,x) := by
    obtain ⟨U,hU,hU'⟩ := strip_rep hΦ
    rw [← hU']
    exact Framed.strip_slice hU _
  obtain ⟨h₆,h₂⟩ := (homOne_iff hs).mp ⟨z.1.fst.fst,hz⟩
  obtain ⟨⟨P,y,hy⟩,he,-⟩ := (h.annular_energy σ hf hF h₆ h₂ hT.velocity_two).1
  have hu : ((Graph.position z.1.snd).value : Space → ℂ) =ᵐ[volume]
      fun x => wave (jointPhase D σ) f (initial D.toFramed,x) := by
    rw [← z.2.1]
    exact hz
  have hc := hessian_compare h.chart hΦ (initial D.toFramed) z.1.snd hu
  refine ⟨hF,⟨z,P,y,hz,hz',?_,hy⟩,hc.1,hc.2,he.trans_eq ?_⟩
  · refine WithLp.ofLp_injective 1 (Prod.ext (Subtype.ext (Lp.ext ?_)) (Lp.ext ?_))
    · exact (hy.position (initial D.toFramed)).trans hz.symm
    · exact (hy.velocity (initial D.toFramed)).trans hz'.symm
  · rw [show (10:ℝ) ^ 6 * K ^ 2 = 100 * (10 ^ 4 * K ^ 2) by ring]

end Waves

end Curvature.Strategy.PrefixWaves
